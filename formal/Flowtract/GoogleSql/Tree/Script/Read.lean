import Flowtract.GoogleSql.Tree.Read
import Flowtract.GoogleSql.Analyzer.OwnNames
import Flowtract.GoogleSql.Tree.Zone
import Flowtract.GoogleSql.Tree.Script.Inline
import Flowtract.GoogleSql.Tree.Template
import Flowtract.GoogleSql.Tree.Script.Zoned
import Flowtract.GoogleSql.Tree.Script.Kept
import Flowtract.GoogleSql.Tree.Script.Items
import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.GoogleSql.Tree.Script.Nodes
import Flowtract.GoogleSql.Core.Operands
import Flowtract.GoogleSql.Tree.Script.Passed
import Flowtract.GoogleSql.Tree.Script.VariablesCommand
import Flowtract.GoogleSql.Tree.Script.Undone
import Flowtract.GoogleSql.Tree.Script.AimShape
import Flowtract.GoogleSql.Tree.Script.Rounds
import Flowtract.GoogleSql.Tree.Script.Inner
import Flowtract.GoogleSql.Tree.Script.Placed
import Flowtract.GoogleSql.Settings
import Flowtract.GoogleSql.Tree.Pruned
import Flowtract.GoogleSql.Added
import Flowtract.GoogleSql.PartitionBy

/-!
# Flowtract.GoogleSql.Tree.Script.Read — reading the statements of a script

`Script.Item.read` turns the analyzer's answer for one statement into `Command`s. It works in three steps.

1. **A variable is a table.** The analyzer is told the variables as constants without a value (`Scope.extend`) and answers a
   `ResolvedConstant` where one is read. This is replaced by a scalar subquery over the variable's table, which has one row and one
   column. An array is held there as the only field of a STRUCT (`heldIn`): writing a table makes an empty array of a NULL one, and a
   variable may hold a NULL array. Whether it holds it or an empty one the pages do not say, so either is permitted, settled when the value is given (`Rests`, `heldValue`). In an expression that reads two variables, or a variable beside a subquery, and in the conditions of joins and the ON of a MERGE
   the variable's table is instead joined to the rows that the expression is computed for
   (`Scope.addReads`, `Scope.ownRow`, `stmtFields`), not in the clauses of a MERGE, whose expressions may meet a row without a source; it has exactly one row, so that those rows stay what they are.
   Where there is no FROM, the variables are added to the one row by a projection each (`addVariables`): a join could drop the row in the model.
2. **The answer is read by rules** (`rawRule`), as that of a query: every field is read or refused, and what was read can be written
   back (`raw_written`). So nothing is dropped silently.
3. **The raw statement becomes a `Command`** (`RawStmt.commands`): a new row gets one expression for every column of the table.

What is read and not used, with the reason:

* `column_access_list`, the alias of the target — how the statement came to its columns; the expressions say it again.
* `partition_by_list`, `cluster_by_list` — how the rows are stored, not which rows there are.
* the options of a new table in `harmlessOptions`; another option is refused. An expiry of partitions, here or in an ALTER of a table
  the script made, is written to `Scope.fading`: from such a table rows can go at any time, and the caller has to say so in the
  statements (`Translate.operationCommands`) or refuse them (`Translate.checkScopes`). A demanded
  partition filter makes a later query without one fail; that every query has it is a **premise** outside the model, written to
  `Scope.notes`.
  `expiration_timestamp` is accepted if it is a number of hours or days after the current time (also for the target): dbt writes
  it for its intermediate tables. That the script ends before that time is a **premise** outside the model, written to `Scope.notes` (`expiryNotes`).
* the options of a column of a new table in `columnOptions`, with a constant as the value; another one is refused, because a rounding
  mode changes the values that are written, and a policy what a reader gets.
* `description` of an ASSERT — the text of the error.
* GRANT of a role in `plainRoles` or of one the organisation defines (`rolesNotes`), and an ALTER that only sets options in `describingOptions` (of a column: in `columnOptions`): they give someone more rights, or change what
  is written about an object, never its rows or columns, and no later statement depends on them. They give no command. That they
  succeed is a **premise** outside the model, written to `Scope.notes`. REVOKE and every other option are refused: what each does to
  later statements is in `Script/Passed.lean`.
  An expiry of partitions of a table that the script made is written to `Scope.fading`, as above.

**Default values.** The analyzer never says what the default of a column is, neither at a DEFAULT nor at a column an INSERT leaves out.
`Default` keeps what the statement creating or altering the table wrote; its value is computed by the statement that writes the row. BigQuery
computes it when the row is written, which is not the moment the statement begins. So the current time in a default is read as a function of its
own (`atWriting`): a value of its type of which nothing more is known, not equal to CURRENT_TIMESTAMP in the same statement. A default Flowtract
has no meaning for does not refuse the statement that defines it, only one that uses it. For a table that is there before the
run the defaults are those of its creation: a **premise** outside the model, written to `Scope.notes` where it is used.

**ALTER TABLE on columns** (`Scope.alterOf`). The actions are applied in their order to what is known of the table. If they change the
columns, the table is replaced, in one command, by a query on its present content (`ScopeTable.remake`); if only NOT NULL or a default
changes, there is no command. That BigQuery allows the change is a **premise** outside the model.

**CREATE TABLE LIKE, COPY and CLONE** take over the columns of a table; COPY and CLONE its rows as well. They also take over NOT NULL,
lengths and defaults. These are known for a table of the script; for another table that there are none is a **premise** outside the model,
which `Translate.checkScopes` compares with the declared schemas.

**Values on rows a condition drops.** The meaning of UPDATE and MERGE (`Dml.Ev`) evaluates a new value where it is needed. An engine may
evaluate it on a row that the condition, or a clause, drops, as in a query. So the statement gets a query beside it that computes the
values and the conditions of the clauses above a condition that is never TRUE (`Target.beside`): the meaning of queries permits exactly
those errors (`Core.Rel.Early`), and nobody reads its rows.

**Source rows a statement does not use.** `UPDATE … FROM` and a MERGE that does nothing with some rows of its source drop these rows, as the join and
the WHERE of a query do. An engine may apply that inside the source first, and an outer join there is then met without a partner it has
(`Rel.restricts`). The meaning of the statement reads the source whole, so the source is put beside the statement under a condition as well
(`Clause.spares`), also where every new value is a column. A MERGE that inserts or changes with every source row drops none.

A temporary function is replaced by its body before the rules read an answer (`Script.Inline`). CREATE TEMP FUNCTION gives no command.

Refused: a function that stays after the script, one in another language than SQL, one whose body has a query or whose parameters have
no type; the use of a default value that is not known, the UPDATE of a field of a STRUCT, nested changes of arrays, THEN RETURN, ON CONFLICT, ASSERT_ROWS_MODIFIED,
generated columns, constraints but keys that are not enforced (in CREATE TABLE a primary key only), a new column with NOT NULL or a default in ALTER TABLE, the conversions of a column that are not in `widening`,
a new type in ALTER TABLE with a limit inside, and `SET (a, b) = e` where `e` can be a NULL STRUCT: the documents do not say what then happens.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-! ## What is visible -/

/-- **What is known of the value a column gets when a statement gives it none.**

意味: 文が値を与えない列に入る値について、分かっていること。

* `none` — 既定の値が無い。NULL が入る（配列の列では、書き込むと空の配列になる）
* `expr` — 既定の値の式。`written` は書かれた式の写しで、2 つの既定の値を比べるのに使う。`value` は、読み取った式
* `unknown` — 分からないか、書かれているが Flowtract が扱えない。`why` は、その理由 -/
inductive Default where
  | none
  | expr (written : Kept) (value : Expr)
  | unknown (why : String)

/-- 意味: `a` の既定の値について分かっていることが、`b` でも同じであること。`a` で分からないものは、使う文を断ってあるので、何でもよい。 -/
def Default.keptBy : (a b : Default) → Bool
  | .unknown _, _ => true
  | .none, .none => true
  | .expr a _, .expr b _ => decide (a = b)
  | _, _ => false

/-- 意味: テーブルの分割とクラスタ化。初めは、テーブルを作る文に書かれた分割の式とクラスタ化の列（`unnumbered`）。次は、書かれていないものを引き継いだ、スクリプトの外の
テーブルの名前で、無ければ「なし」。どちらも同じテーブルは、分割もクラスタ化も同じである。 -/
abbrev SplitForm := (List Kept × List Kept) × Option String

/-- 意味: 文が書いてよいテーブルの、列と制限と既定の値。`made` は、スクリプトの中で作られたこと。`defaults` に無い列の既定の値は、
分からない。`even` は、テーブルを作る文に書かれた既定の丸め方（`Limit.even`）。後から加える列が引き継ぐ。
`filtered` は、パーティションの列で絞らない問い合わせを断る設定を、作る文が付けたこと（スクリプトの外のテーブルから引き継ぎ、文に書かれていなければ「なし」）、`expires` は、期限を付けて作られたこと。
`laid` は、分割とクラスタ化のうち分かっているもの（`SplitForm`）で、句が実行ごとに違う値を使うものも入る。`steady` は、それがどの実行でも同じであること。
`drawn` は、列の制限が、実行の前から在る対象のテーブルのものに基づくとき、作成の文がそのテーブルに残した制限の一覧。対象のテーブルと、LIKE、COPY、CLONE でその制限を引き継いだテーブル（何度引き継いでも）にある。 -/
structure ScopeTable where
  name : String
  cols : List (String × Ty)
  limits : List Limit := []
  made : Bool := false
  defaults : List Default := []
  even : Option Bool := none
  filtered : Option Bool := some false
  expires : Bool := false
  laid : SplitForm := (([], []), none)
  steady : Bool := false
  drawn : Option (List String) := none

/-- 意味: テーブルの、分割とクラスタ化。分からないか、実行ごとに違いうるなら「なし」。 -/
def ScopeTable.form (t : ScopeTable) : Option SplitForm := if t.steady then some t.laid else none

/-- 意味: テーブルの、分割の式とクラスタ化の列。どちらも空の並びなら、分割もクラスタ化もされていない。スクリプトの外のテーブルから引き継いだものがあれば、分からないので「なし」。 -/
def ScopeTable.split (t : ScopeTable) : Option (List Kept × List Kept) := t.form.bind fun f => if f.2.isNone then some f.1 else none

/-- 意味: `i` 番目の列の既定の値。 -/
def ScopeTable.initial (t : ScopeTable) (i : Nat) : Default := (t.defaults[i]?).getD (.unknown "it is not known")

/-- 意味: 2 つのテーブルが同じ列を持つのに、`own` で分かっている既定の値が `after` で違うとき、その最初の列の名前。列が違うときは、
ここでは比べない（`stagesConv` が断る）。 -/
def ScopeTable.difference (own after : ScopeTable) : Option String :=
  if own.cols ≠ after.cols then none
  else (List.range own.cols.length).findSome? fun i =>
    if (own.initial i).keptBy (after.initial i) then none else some (((own.cols[i]?).map (·.1)).getD "")

/-- 意味: 変数。`name` は書かれた名前、`table` は、値を持つ 1 行 1 列のテーブルの名前。 -/
structure ScopeVar where
  name : String
  type : Ty
  table : String

/-- **Which moment a function asks for, by its name.** Outside a transaction every function gets the moment at which its statement begins. In a
transaction CURRENT_TIMESTAMP, CURRENT_DATE and CURRENT_TIME give the moment at which the transaction began, and CURRENT_DATETIME that at
which the statement begins (https://docs.cloud.google.com/bigquery/docs/transactions does not list it). For a CAST with FORMAT, which takes a
missing year or month from the current date, the documents do not say it.

意味: トランザクションの中で、関数がどの時刻を使うか。

* `transaction` — トランザクションが始まった時刻
* `statement` — 文が始まる時刻
* `unsaid` — 公式の文書が述べていない -/
inductive NowKind where
  | transaction
  | statement
  | unsaid
  deriving DecidableEq, Repr

/-- 意味: 関数の意味が、現在の時刻を使うこと。 -/
def Op.asksNow : Op → Bool
  | .fn f | .safe f => f.readsClock
  | .byForm _ l => l.any fun x => x.now || x.fn.readsClock
  | .atNow .. => true
  | _ => false

/-- 意味: 解析器での名前 `n` の関数が使う、現在の時刻の種類。時刻を使わなければ「なし」。 -/
def nowKind? (n : String) : Option NowKind :=
  if ops.any fun x => x.1.1 == n && x.2.asksNow then
    some (if ["GoogleSQL:current_timestamp", "GoogleSQL:current_date", "GoogleSQL:current_time"].contains n then .transaction else .statement)
  else none

/-- 意味: メッセージ `m` の中の関数の呼び出しと、書式を指定した変換が使う、現在の時刻の種類。変換では、書式に年や月があるかを見ずに、使うとする。 -/
def nowKinds (m : Msg) : List NowKind :=
  [NowKind.transaction, .statement, .unsaid].filter fun k => tally (fun _ => false) (fun y =>
    (y.type == "googlesql.ResolvedCastProto" && (y.get? "format").isSome && k = .unsaid) || y.type == "googlesql.FunctionRefProto" && match y.get? "name" with
      | some [.str n] => nowKind? n == some k
      | _ => false) m != 0

/-- **What a script needs of the partitioning and the clustering of a table it takes them over from.**

意味: LIKE、COPY、CLONE の元のテーブルの、分割とクラスタ化に求めること。

* `free` — 列 `column` が使われていないこと。新しいテーブルで、ALTER がその列を消すか、名前を変えるか、別の型にする。`converts` が真なら、別の型にするだけで、分割にだけ使われていなければよい
* `split` — 分割されていること。新しいテーブルに、絞り込みの必須化か、分割の期限を付ける。`timed` が真なら、日付か時刻で分割されていること -/
inductive Need where
  | free (column : String) (converts : Bool)
  | split (timed : Bool)
  deriving DecidableEq, Repr

/-- 意味: スクリプトの外のテーブルから LIKE、COPY、CLONE で引き継ぐことについて、すべてのノードを読んだ後に確かめるもの。順に、元のテーブルの名前、文が既定の丸め方を自分で書くか、
パーティションの条件の要求を FALSE と書いて外すか、元のテーブルの分割とクラスタ化に求めること。 -/
abbrev Taken := String × (Bool × Option String) × List Need

/-- 意味: テーブルの主キーと外部キーについて、文から分かること。

* `fresh` — 文が、テーブルを新しく作ったか、消した。キーは無い
* `unsure` — 前から在ったかもしれないので、キーがあるかは分からない
* `took` — 文が、テーブル `source` を元に LIKE、COPY、CLONE で作った。主キーも外部キーも、元のものを引き継ぐ
* `key` — 主キー（名前が「なし」）か、その名前の外部キーが、`columns` に在るか、無いか（`columns` が「なし」）。名前の無い外部キーでは、名前は空の文字列
* `refers` — 外部キーが、テーブル `to` の、番号が `places` の列を指すこと。`types` は、キーの列の型、`columns` は、文から見えるテーブルなら、その列
* `touched` — 前の実行のキーが残っているかもしれないときに、文が列 `column` を消すか、名前か型を変えたこと。`absent` は、そのとき無いと分かっていたキーの名前 -/
inductive KeyFact where
  | fresh
  | unsure
  | took (source : String)
  | key (name : Option String) (columns : Option (List String))
  | refers (to : String) (places : List Int) (types : List (Option Core.SqlType)) (columns : Option (List (String × Option Core.SqlType)))
  | touched (column : String) (absent : List (Option String))
  deriving DecidableEq, Repr

/-- 意味: テーブル `t` の主キーの列。無いと分かっていれば、内側の「なし」。分からなければ「なし」。 -/
def primaryOf? (t : String) : List (String × KeyFact) → Option (Option (List String))
  | [] => none
  | (n, f) :: l => if n ≠ t then primaryOf? t l else match f with
    | .fresh => some none
    | .unsure => none
    | .took s => primaryOf? s l
    | .key none b => some b
    | .key (some _) _ | .refers .. | .touched .. => primaryOf? t l

/-- 意味: テーブル `t` を LIKE、COPY、CLONE で作ったときの、元のテーブル。スクリプトの中でさらに元があれば、最初のもの。`plain` が真なら、その後に文がキーを加えるか消したテーブルより前へは、たどらない。元が無ければ「なし」。 -/
def tookFrom? (plain : Bool) (t : String) : List (String × KeyFact) → Option String
  | [] => none
  | (n, f) :: l => if n ≠ t then tookFrom? plain t l else match f with
    | .took s => (tookFrom? plain s l).or (some s)
    | .fresh | .unsure => none
    | .key .. => if plain then none else tookFrom? plain t l
    | .refers .. | .touched .. => tookFrom? plain t l

/-- 意味: 主キーを引き継いだかもしれないか、外部キーを引き継いだかもしれないテーブルの、文が消すか、名前か型を変えた列。テーブル、列、元のテーブル、そのとき無いと分かっていたキーの名前。 -/
def movedTaken : List (String × KeyFact) → List (String × String × String × List (Option String))
  | [] => []
  | (t, .touched c absent) :: l => ((tookFrom? false t l).map fun s => (t, c, s, absent)).toList ++ movedTaken l
  | _ :: l => movedTaken l

/-- LIKE, COPY and CLONE keep the names of the keys (observed 2026-12-26): `IF NOT EXISTS` with the name of an inherited key adds nothing.

意味: テーブル `t` に、キー `k`（主キーなら「なし」、外部キーならその名前）が在るかどうか。引き継いだキーは、元と同じ名前を持つ。分からなければ「なし」。 -/
def hasKey? (t : String) (k : Option String) : List (String × KeyFact) → Option Bool
  | [] => none
  | (n, f) :: l => if n ≠ t then hasKey? t k l else match f with
    | .fresh => some false
    | .unsure => none
    | .took s => hasKey? s k l
    | .key k' b => if k' = k then some b.isSome else hasKey? t k l
    | .refers .. | .touched .. => hasKey? t k l

/-- 意味: テーブル `t` のキーが、すべて、スクリプトの文から分かること。スクリプトがそのテーブルを新しく作ったときだけである。 -/
def knowsKeys (t : String) : List (String × KeyFact) → Bool
  | [] => false
  | (n, f) :: l => if n ≠ t then knowsKeys t l else match f with
    | .fresh => true
    | .unsure | .took _ => false
    | .key .. | .refers .. | .touched .. => knowsKeys t l

/-- 意味: テーブル `t` のキーが、引き継いだものも含めて、すべて、スクリプトの文から分かること。 -/
def knowsTaken (t : String) : List (String × KeyFact) → Bool
  | [] => false
  | (n, f) :: l => if n ≠ t then knowsTaken t l else match f with
    | .fresh => true
    | .unsure => false
    | .took s => knowsTaken s l
    | .key .. | .refers .. | .touched .. => knowsTaken t l

/-- BigQuery gives the new table of LIKE, COPY and CLONE the primary key and the foreign keys of the source (observed 2026-12-26).

意味: テーブル `t` に在ると分かっているキーの、名前と列。LIKE、COPY、CLONE で引き継いだものを含む。`seen` は、もう見たキーの名前。名前の無い外部キーは、どれも挙げる。 -/
def keyedBy (t : String) (seen : List (Option String)) : List (String × KeyFact) → List (Option String × List String)
  | [] => []
  | (n, f) :: l => if n ≠ t then keyedBy t seen l else match f with
    | .fresh | .unsure => []
    | .took s => keyedBy s seen l
    | .key k b => if seen.contains k then keyedBy t seen l else ((b.map (k, ·)).toList ++ keyedBy t (if k = some "" then seen else k :: seen) l)
    | .refers .. | .touched .. => keyedBy t seen l

/-- 意味: テーブル `t` に無いと分かっているキーの名前。 -/
def absentKeys (t : String) (ks : List (String × KeyFact)) : List (Option String) :=
  (ks.filterMap fun | (n, .key k none) => if n = t then some k else none | _ => none).filter fun k => hasKey? t k ks = some false

/-- 意味: LIKE、COPY、CLONE で作ったテーブルと、その元のうち、元にキーが一つも無いとは、スクリプトの文から分からないもの。`sure` が真なら、元のキーがすべて分かるものも除く。行がそのキーを守ることは、モデルの中で確かめる（`Scope.keyChecks`）。 -/
def tookKeys (sure : Bool) : List (String × KeyFact) → List (String × String)
  | [] => []
  | (n, .took s) :: l => (if knowsTaken s l && (sure || (keyedBy s [] l).isEmpty) then [] else [(n, (tookFrom? true s l).getD s)]) ++ tookKeys sure l
  | _ :: l => tookKeys sure l

/-- 意味: LIKE、COPY、CLONE で作ったテーブルと、その元のうち、文を送る時に、元に外部キーが在ると、スクリプトの文から分かるもの。元を後で消しても、含む。 -/
def tookForeign : List (String × KeyFact) → List (String × String)
  | [] => []
  | (n, .took s) :: l => (if (keyedBy s [] l).any (·.1.isSome) then [(n, s)] else []) ++ tookForeign l
  | _ :: l => tookForeign l

/-- 意味: 列の名前が同じであること。大文字と小文字は区別しない。 -/
def sameColumn (a b : String) : Bool := LetterCase.letterKey a == LetterCase.letterKey b

/-- The documentation of primary and foreign keys names these types, and BigQuery was seen to take BYTES (2026-12-26).

意味: キーの列にしてよい型。 -/
def keyTypes : List Core.SqlType := [.bignumeric, .bool, .bytes, .date, .datetime, .int64, .numeric, .string, .timestamp]

/-- 意味: キーの列に使えるものを言う文。 -/
def keyUsable : String :=
  "columns of the table, each once, at most 16, of the types BIGNUMERIC, BOOL, BYTES, DATE, DATETIME, INT64, NUMERIC, STRING, TIMESTAMP"

/-- 意味: 列の並び `cs` を、列が `cols` のテーブルのキーにできない理由。できるなら「なし」。どの列もテーブルにちょうど 1 度だけあり、並びの中で重ならず、型が `keyTypes` にあり、数が 1 から 16 であることを求める。 -/
def keyColumnFault? (cols : List (String × Option Core.SqlType)) (cs : List String) : Option String :=
  if cs.isEmpty || cs.length > 16 then some "a key of no column or of more than 16 columns"
  else if (cs.map LetterCase.letterKey).eraseDups.length ≠ cs.length then some "a key with the same column twice"
  else cs.findSome? fun c => match cols.filter fun x => sameColumn x.1 c with
    | [(_, some t)] => if keyTypes.contains t then none else some ("a key on the column " ++ c ++ " of the type " ++ t.text)
    | [(_, none)] => some ("a key on the column " ++ c ++ ", whose type has no values here")
    | _ => some ("a key on the column " ++ c ++ ", which the table does not have")

/-- 意味: 番号が `places` の列の、名前と型。番号の列が無ければ「なし」。 -/
def columnsAt? (cols : List (String × Option Core.SqlType)) (places : List Int) : Option (List (String × Option Core.SqlType)) :=
  places.mapM fun i => if i < 0 then none else cols[i.toNat]?

/-- BigQuery was seen (2026-12-26) to remove the foreign keys to a table that is replaced or dropped, or loses its primary key (`GoogleSql.endedText`).

意味: テーブルについてのこの事実の後に、そのテーブルを指す外部キーがどれもなくなっていること。テーブルが作り直されたか、主キーが消された。 -/
def KeyFact.ends : KeyFact → Bool
  | .fresh | .took _ | .key none none => true
  | _ => false

/-- **The keys that a table can have, and that its rows are asked to satisfy.** They come from the statements and, for a table that is there before the first statement, from what any
entry of the project declares on it.

意味: 事実の並びの時点で、テーブル `t` に在るかもしれないキー。`known` は、最初の文の前から在るかもしれないキーと、そのテーブル。`gone` は、後の文が消したキーの名前、`over` は、後に作り直されたか主キーを失ったテーブルで、それを指す外部キーは挙げない。
`ends` が偽なら、それも挙げる。LIKE、COPY、CLONE で作ったテーブルでは、元のもの。指すテーブルの列が分からない外部キーは、挙げない。 -/
def keysOf (known : List (String × TableKey)) (ends : Bool) (t : String) (gone : List (Option String)) (over : List String) : List (String × KeyFact) → List TableKey
  | [] => known.filterMap fun x => if x.1 = t && !gone.contains x.2.name && !x.2.refers.any (over.contains ·.1) then some x.2 else none
  | (n, f) :: l =>
    let over' := if ends && f.ends then n :: over else over
    if n ≠ t then keysOf known ends t gone over' l else match f with
    | .fresh => []
    | .took s => keysOf known ends s gone over' l
    | .key k none => keysOf known ends t (k :: gone) over' l
    | .key none (some cs) => (if gone.contains none then [] else [⟨none, cs, none⟩]) ++ keysOf known ends t gone over' l
    | .refers to places _ cols => (match l, cols.bind (columnsAt? · places) with
      | (m, .key (some k) (some cs)) :: _, some ps => if m = t && !gone.contains (some k) && !over.contains to then [⟨some k, cs, some (to, ps.map (·.1))⟩] else []
      | _, _ => []) ++ keysOf known ends t gone over' l
    | .unsure | .key (some _) (some _) | .touched .. => keysOf known ends t gone over' l

/-- 意味: `n` の列 `c` を、文が宣言した、まだ在る外部キーが指すこと。 -/
def referredTo (n c : String) (ks : List (String × KeyFact)) : Bool :=
  ((ks.map (·.1)).eraseDups.flatMap fun t => keysOf [] true t [] [] ks).any fun k => k.refers.any fun r => r.1 = n && r.2.any (sameColumn c)

/-- BigQuery refuses a key to the table itself and one to a table of another project (documentation, and observed 2026-12-26 for the first, also with CREATE OR REPLACE).

意味: 名前だけを見て、テーブル `name` の外部キーがテーブル `to` を指せない理由。指せるなら「なし」。 -/
def foreignFault? (name to : String) : Option String :=
  match Analyzer.nameParts? name, Analyzer.nameParts? to with
  | some (p, _), some (q, _) =>
    if LetterCase.letterKey to = LetterCase.letterKey name then some "a foreign key to the same table"
    else if LetterCase.letterKey p ≠ LetterCase.letterKey q then some ("a foreign key to " ++ to ++ ", a table of another project")
    else none
  | _, _ => some "a foreign key from or to a table without the name project.dataset.table"

/-- The order in which a foreign key names the columns of the primary key is free (observed 2026-12-26).

意味: 型が `types` の列の外部キーが、列が `cols` のテーブル `to` の、番号が `places` の列を指せない理由。`primary` は、そのテーブルの主キーについて分かっていること（`primaryOf?`）。断る理由が無ければ「なし」。 -/
def referenceFault? (to : String) (cols : List (String × Option Core.SqlType)) (places : List Int) (types : List (Option Core.SqlType)) (primary : Option (Option (List String))) : Option String :=
  match columnsAt? cols places with
  | none => some ("a foreign key to a column that is not found in " ++ to)
  | some cs =>
    if cs.map (·.2) ≠ types then some ("a foreign key whose columns do not have the number and the types of the columns of " ++ to ++ " it refers to")
    else if (cs.map (LetterCase.letterKey ·.1)).eraseDups.length ≠ cs.length then some ("a foreign key to a column of " ++ to ++ " that it names twice")
    else match primary with
    | none => none
    | some none => some ("a foreign key to " ++ to ++ ", which has no primary key then")
    | some (some ps) => if ps.length = cs.length ∧ ps.all (fun p => cs.any fun c => sameColumn p c.1) then none else
        some ("a foreign key to other columns of " ++ to ++ " than its primary key (" ++ ", ".intercalate ps ++ ")")

/-- 意味: 文が作るか消す、保存した行を持たないものの種類。外部テーブルでは、文が書いた列（列の一覧の無い文では空）と、その終わりに並ぶ WITH PARTITION COLUMNS の列の数と、疑似列 `_FILE_NAME` を持つこと。 -/
inductive ObjectKind where
  | files (cols : List Col) (parts : Nat) (named : Bool)
  | view
  | model
  | schema
  deriving DecidableEq

/-- 意味: 種類を、文に書く語で表したもの。 -/
def ObjectKind.said : ObjectKind → String
  | .files .. => "EXTERNAL TABLE"
  | .view => "VIEW"
  | .model => "MODEL"
  | .schema => "SCHEMA"

/-- 意味: 作るか消す文が 1 つ、保存した行を持たないもの `name` について残したこと。`there` は、文の後に在ること。 -/
structure ScopeObject where
  name : String
  kind : ObjectKind
  there : Bool := true
  deriving DecidableEq

/-- 意味: 作るノードが後で動き、前までの実行が残した内容をこのノードが読むテーブル。`name` はその名前、`past` は、その内容の名前、`cols` は、作者が宣言した、その内容の列の名前と型（値の意味を持たない型なら「なし」）。 -/
structure Opening where
  name : String
  past : String
  cols : List (String × Option Ty)

/-- **What a statement of a script sees.**

意味: 文の前に見えるもの。

* `target` — パイプラインのテーブルの名前
* `ended` — 前のジョブとともに消えた一時テーブルの名前。後のジョブは、同じ名前のテーブルを作れない（`Scope.unended`）
* `tables` — いま有る、文が書いてよいテーブル。最初は、対象が既にあるときの対象だけ
* `dropped` — スクリプトが消したテーブル
* `vars` — いまのジョブの変数。後に宣言したものが先に並ぶ。同じ名前を違う型で宣言し直すと、前のものも残り、名前は先に並ぶほうを指す（`Scope.var?`）
* `funs` — スクリプトが作った関数のうち、いま使えるもの。一時的な関数は、作ったジョブの中だけ
* `templates` — スクリプトが作った関数のうち、解析器が呼び出しごとに本体を展開するもの（`ANY TYPE` の引数があるか、本体に問い合わせがある）で、いま使えるもの。`funs` には入らない
* `functions` — ここまでのすべてのジョブで、スクリプトが作った関数の名前
* `job` — ジョブの番号。変数のテーブルの名前を、ジョブごとに違うものにする
* `notes` — ここまでの文について、モデルの外で確かめること。行と列を変えないので読み飛ばした文が成功すること、など
* `assumed` — LIKE、COPY、CLONE の元のうち、スクリプトから見えないもの（`Taken`）。そこから作ったテーブルについて、文が元の分割とクラスタ化に求めることがあるときにも、それとともに加わる
* `copied` — LIKE、COPY、CLONE の元のテーブル。スクリプトの外のものについては、NOT NULL、長さ、既定の値が無いことを前提にしている。元のテーブルが
  分割の期限を持つなら、新しいテーブルも持つので、変換が断る（`Translate.checkScopes`）
* `fading` — 文が分割の期限を設定したテーブルと、そこから LIKE、COPY、CLONE で作ったテーブル。どの行も、いつ消えてもよいものとして扱う。消して作り直しても、
  ここからは除かない
* `within` — トランザクションの中なら、その中のここまでの文が使った、現在の時刻の種類
* `undoing` — `ROLLBACK` で終わるトランザクションの中なら、元に戻すテーブル
* `zone` — いまのジョブで `SET @@time_zone` が決めた、既定のタイムゾーン。無ければ、ジョブの始まりのまま
* `folded` — いま使える関数のうち、UTC で計算した定数が本体に残るものの名前。`SET @@time_zone` の後では使えない。残る関数は、後のジョブでもここに残る
* `codes` — 作った関数の名前と、それを作った、書かれたままの文と、本体に書かれた名前（`Script.Item.body`）
* `kinds` — GRANT と ALTER の、対象の名前と、文に書かれた対象の種類（`TABLE`、`VIEW` など）
* `replaced` — CREATE OR REPLACE TABLE の時点で、スクリプトの前から在るかもしれなかったテーブルと、文が求める分割とクラスタ化（`Scope.replacing`）。「なし」なら、分からないか、実行ごとに違いうる
* `awaited` — すぐ前の文が FOR の問い合わせ（`ItemKind.listed`）なら、次の文が変数に入れなければならない行
* `procedures` — ここまでのすべてのジョブで、スクリプトが作った手続きの名前
* `answered` — ここまでのすべてのジョブで、契約の述べる効果で置き換えた処理の、契約を引いたときの名前
* `unsettled` — `answered` のうち、いまのジョブの、最後の `SET @@time_zone` の後のもの。既定のタイムゾーンを変えたかもしれない
* `keys` — テーブルの主キーと外部キーについて分かっていること。新しいものが先（`KeyFact`）
* `given` — 契約の述べる処理が書くテーブルのうち、その代わりの文をまだ読んでいないもの。処理がテーブルを作り直すとは限らないので、前からのキーが残っていてもよい
* `wrote` — 同じ処理が書くテーブルのうち、代わりの文をもう読んだもの。処理の途中の状態は無いので、そのキーは、最後の文の後に確かめる（`Scope.keyChecks`）
* `seen`、`owed`、`known`、`anytime` — 対象のほかの、宣言された依存先のテーブルの列と、ツールが設定から書く外部キーと、最初の文の前から在るかもしれないキーと、文のどの間にも現れうるキー（`Surroundings`）
* `stands` — ほかのノードが先に作り終えていて、必ず在るテーブル（`Surroundings.stands`）
* `visits` — ここまでの文が読むか変えるテーブルのうち、スクリプトがそれまでに作ったものでないものと、`target` の、文に書かれた名前と、その文（`Scope.visitsOf`）
* `objects` — ここまでの文が作ったか消した、保存した行を持たないもの（外部テーブル、ビュー、モデル、データセット）についての記録。新しいものが先
* `sure` — ここまでの文が、どの道でも作った関数と手続きの名前（`Script.Item.makes`）
* `met` — ここまでの文が使うもののそれぞれと、その文より前の `sure`（`Script.Item.uses`）
* `opening` — 前までの実行が残した内容を読むテーブル（`Surroundings.opening`）
* `begun` — そのうち、読む文より先に、このスクリプトが、無ければ作ってあるもの（`Scope.beginOf`）
* `commands` — ここまでの文のすること。順に並ぶ -/
structure Scope where
  target : String
  tables : List ScopeTable := []
  dropped : List String := []
  vars : List ScopeVar := []
  funs : List ScopeFun := []
  functions : List String := []
  job : Nat := 0
  notes : List String := []
  ended : List String := []
  copied : List String := []
  within : Option (List NowKind) := none
  undoing : Option (List Saved) := none
  fading : List String := []
  zone : Option ZoneSet := none
  folded : List String := []
  codes : List (String × String × Option BodyNames) := []
  assumed : List Taken := []
  kinds : List (String × String) := []
  replaced : List (String × Option SplitForm) := []
  awaited : Option RoundRow := none
  procedures : List String := []
  answered : List String := []
  unsettled : List String := []
  templates : List ScopeTemplate := []
  keys : List (String × KeyFact) := []
  given : List String := []
  wrote : List String := []
  seen : List (String × List (String × Option Ty)) := []
  owed : List (List String × String × List Int × List (Option Core.SqlType) × Option (List (String × Option Core.SqlType))) := []
  known : List (String × TableKey) := []
  stands : List String := []
  anytime : List (String × TableKey) := []
  visits : List (String × Command) := []
  objects : List ScopeObject := []
  altered : List String := []
  sure : List String := []
  met : List (Needed × List String) := []
  opening : List Opening := []
  begun : List String := []
  commands : List Command := []

/-- 意味: いま使える、本体を読む関数の名前。 -/
def Scope.callable (s : Scope) : List String := s.funs.map (·.name) ++ s.templates.map (·.name)

/-- 意味: いま使える、本体を読む関数のすべて。 -/
def Scope.readables (s : Scope) : List (ScopeFun ⊕ ScopeTemplate) := s.funs.map .inl ++ s.templates.map .inr

/-- 意味: データセットについての記録であること。データセットの名前は、テーブル、ビュー、モデルの名前とは別のものである。 -/
def ObjectKind.apart : ObjectKind → Bool | .schema => true | _ => false

/-- 意味: 名前 `name` について、いちばん後の文が残した記録。`apart` は、データセットの名前であること。文が何も言っていなければ「なし」。 -/
def Scope.object? (s : Scope) (name : String) (apart : Bool := false) : Option ScopeObject := s.objects.find? fun o => o.name == name && o.kind.apart == apart

/-- 意味: 記録の一覧（新しい順）から、名前ごとに、いちばん新しいものだけを残したもの。 -/
def latest : List ScopeObject → List ScopeObject
  | [] => []
  | o :: r => o :: (latest r).filter (·.name != o.name)

/-- 意味: 文の後に在る、外部テーブル、ビュー、モデル。 -/
def Scope.present (s : Scope) : List ScopeObject := (latest (s.objects.filter (!·.kind.apart))).filter (·.there)

/-- 意味: 外部テーブルを作る文があったこと。 -/
def Scope.outer (s : Scope) : Bool := s.present.any fun o => match o.kind with | .files .. => true | _ => false

/-- 意味: 外部テーブルかビューを作る文があったこと。どちらも、読む文ごとに計算する。 -/
def Scope.shows (s : Scope) : Bool := s.present.any fun o => match o.kind with | .files .. | .view => true | _ => false

/-- 意味: 前の文が作ったか消したものの名前のうち、`name` とは違う書き方で、同じものを指しうるもの。例: データセットの `mart` と `p.mart`、大文字と小文字だけが違うモデルの名前。 -/
def Scope.alias? (s : Scope) (name : String) (apart : Bool) : Option String :=
  (s.objects.find? fun o => o.kind.apart == apart && o.name != name && if apart then mayName (o.name ++ ".x") (name ++ ".x") else mayName o.name name).map (·.name)

/-- **Making what is there already fails**, unless the statement says OR REPLACE or IF NOT EXISTS (`Script.Objects`). The statements before it in the script tell what is there; of a name that none of them
speaks of nothing is known, and the note of the statement asks to confirm that it succeeds.

意味: 種類 `kind` のもの `name` を作る文（`mode` は、その作り方）を断る理由。前の文が同じ名前のものを作っていて、文がいつも失敗するか、別の種類のものについて言っていること。 -/
def Scope.makeFault? (s : Scope) (kind : ObjectKind) (name mode : String) : Option (String × String) :=
  if let some other := s.alias? name kind.apart then some (name ++ ", which can be the same as " ++ other ++ " of a statement before it", "one way to write the name") else
  match s.object? name kind.apart with
  | none => none
  | some o =>
    if o.kind.said ≠ kind.said then some (name ++ ", which a statement before it makes or drops as " ++ o.kind.said, "one kind of object for a name")
    else if o.there && mode == "CREATE_DEFAULT" then some (name ++ ", which a statement before it makes, so that this statement fails in every run", "OR REPLACE, or one statement that makes it")
    else none

/-- **What is there after a statement that makes one.** With IF NOT EXISTS the one that is there stays as it is, with its columns and its files.

意味: 種類と名前が `o` のとおりのものを作る文の後の記録。`mode` は、その作り方。 -/
def Scope.make (s : Scope) (o : ScopeObject) (mode : String) : List ScopeObject :=
  if mode == "CREATE_IF_NOT_EXISTS" && (s.object? o.name o.kind.apart).any (·.there) then s.objects else o :: s.objects

/-- 意味: テーブルを作るか消す文が、前の文の作った外部テーブル、ビュー、モデルの名前 `name` を使うのを断る理由。後で消したものなら、断らない。 -/
def Scope.objectOf (s : Scope) (name : String) : Option (String × String) :=
  ((s.object? name).filter (·.there)).map fun o => (name ++ ", which a statement before it makes as " ++ o.kind.said, "another name for the table")

/-- 意味: スクリプトが作った、ジョブの後にも残る、本体を読める関数と、手続きの名前。本体を読めない関数は入らない。 -/
def Scope.routines (s : Scope) : List String := s.callable.filter (fun f => (lastingParts? f).isSome) ++ s.procedures

/-- 意味: スクリプトが作った、ジョブの後にも残る関数のうち、本体を読まないものの名前と、それを作った文。 -/
def Scope.unread (s : Scope) : List (String × Option String) :=
  (s.functions.filter fun f => (lastingParts? f).isSome && !s.callable.any (sameName · f)).flatMap fun f =>
    match s.codes.filter (·.1 == f) with
    | [] => [(f, none)]
    | l => l.map fun x => (x.1, some x.2.1)

/-- 意味: スクリプトが作った、ジョブの後にも残る関数のすべて（本体を読めるものも）の名前と、本体に書かれた名前。 -/
def Scope.bodies (s : Scope) : List (String × Option BodyNames) := (s.codes.filter fun x => (lastingParts? x.1).isSome).map fun x => (x.1, x.2.2)

/-- 意味: 次のジョブの前に見えるもの。変数と一時的な関数と一時テーブルはジョブとともに終わり、ほかのテーブルと関数は残る。一時テーブルは、名前の部分が
1 つだけのテーブルである（`Scope.createOf`）。 -/
def Scope.nextJob (s : Scope) : Scope :=
  let stays (t : ScopeTable) : Bool := t.name == s.target || (Analyzer.nameParts? t.name).isSome
  { s with vars := [], funs := s.funs.filter (fun f => (lastingParts? f.name).isSome), templates := s.templates.filter (fun f => (lastingParts? f.name).isSome), zone := none, unsettled := [], undoing := none,
             folded := s.folded.filter fun f => (lastingParts? f).isSome, job := s.job + 1, tables := s.tables.filter stays,
           ended := s.ended ++ (s.tables.filter fun t => !stays t).map (·.name) }

/-- 意味: 制限のある列の名前と、その制限。列の順。 -/
def ScopeTable.limited (t : ScopeTable) : List (String × Limit) :=
  (t.cols.zip t.limits).filterMap fun x => if x.2 = {} then none else some (x.1.1, x.2)

/-- 意味: 列の中の制限を、場所とともに言葉にしたもの。`path` は、その場所。 -/
def insideTexts : String → Core.Conv → List String
  | path, .limited l even n scale => [path ++ " " ++ match l with
      | .digits _ => "precision " ++ toString n ++ " and scale " ++ toString scale ++ (if even then " rounded half to even" else " rounded half away from zero")
      | _ => "length " ++ toString n]
  | path, .elems c => insideTexts (path ++ "[]") c
  | path, .full c => (path ++ "[] NOT NULL") :: insideTexts (path ++ "[]") c
  | path, .struct c => insideTexts path c
  | path, .field n c rest => insideTexts (path ++ "." ++ n) c ++ insideTexts path rest
  | path, .needed n c rest => (path ++ "." ++ n ++ " NOT NULL") :: (insideTexts (path ++ "." ++ n) c ++ insideTexts path rest)
  | _, _ => []

/-- The limits in words, for a message. -/
def ScopeTable.limitTexts (t : ScopeTable) : List String :=
  t.limited.map fun x => x.1 ++ " " ++
    " and ".intercalate ((if x.2.required then ["NOT NULL"] else []) ++ (x.2.length.map fun n => "length " ++ toString n).toList ++
      (x.2.digits.map fun d => "precision " ++ toString d.1 ++ (d.2.map fun s => " and scale " ++ toString s).getD "" ++
        (x.2.even.map fun b => if b then " rounded half to even" else " rounded half away from zero").getD "").toList ++
      (x.2.inside.map fun c => "inside it " ++ ", ".intercalate (insideTexts "" c)).toList)

/-- 意味: 文が作るテーブルの名前と、その列の名前と型。テーブルを作らない文では「なし」。 -/
def Command.makes? : Command → Option (String × List (String × Ty))
  | .create n _ _ q => some (n, q.output.map fun x => (x.1, x.2.type))
  | .empty n _ _ cs => some (n, cs.map fun c => (c.name, c.type))
  | .dml .. | .drop .. | .set .. | .assert _ | .query .. | .gated .. => none

/-- 意味: `a` のどの列も、同じ名前の列として `b` に在ること。`types` なら、型も同じであること。名前は、大文字と小文字を区別する。 -/
def columnsWithin (types : Bool) (a b : List (String × Ty)) : Bool :=
  a.all fun c => b.any fun d => decide (c.1 = d.1) && (!types || decide (c.2 = d.2))

/-- 意味: 2 つの列の並びに、同じ名前の列が在ること。`types` なら、型も同じであること。順序は比べない。 -/
def sameColumns (types : Bool) (a b : List (String × Ty)) : Bool := columnsWithin types a b && columnsWithin types b a

/-- 意味: `columnsWithin` が確かめること。 -/
theorem columnsWithin_iff {types : Bool} {a b : List (String × Ty)} :
    columnsWithin types a b = true ↔ ∀ c ∈ a, ∃ d ∈ b, c.1 = d.1 ∧ (types = true → c.2 = d.2) := by
  cases types <;> simp [columnsWithin]

/-- 意味: 丸め方がどこにも書かれていない、テーブル `name` の列について、外で確かめることの文（`roundingNotes`）の、列の名前の後。 -/
def roundingTail (name : String) : String := " of " ++ name ++
  " are rounded with halves away from zero. Confirm outside that neither the table nor its dataset has the default rounding mode ROUND_HALF_EVEN, and that these columns do not have it themselves, if the table is there already."

/-- **Only a rounding mode that is written nowhere is asked for.** A column takes the mode written for it, else the default of its
table, else that of the dataset, else halves away from zero.

意味: テーブル `name` に作る列 `cs` のうち、桁数の指定があり、丸め方がどこにも書かれていないものについて、外で確かめること。 -/
def roundingNotes (name : String) (cs : List (String × Limit)) : List String :=
  let unwritten := cs.flatMap fun c => (if c.2.digits.isSome && c.2.even.isNone then [c.1] else []) ++ c.2.unsaid.map (c.1 ++ ·)
  if unwritten.isEmpty then [] else ["The values written to the columns " ++ ", ".intercalate unwritten ++ roundingTail name]

/-- No statement of an update sets the default rounding mode of the table again, so one that is written after the table was made is not in it.

意味: 前からあるテーブル `name` の既定の丸め方が、作成の文が書くものと同じであるという前提の文。`even` が真なら ROUND_HALF_EVEN。 -/
def modeNote (name : String) (even : Bool) : String :=
  "If the table " ++ name ++ " is there before the run, its default rounding mode is " ++ (if even then "ROUND_HALF_EVEN" else "ROUND_HALF_AWAY_FROM_ZERO") ++
    ", which the statements creating it write: a column that a later statement adds takes it."

/-- 意味: 前からあるテーブルの、列の制限と既定の丸め方について、外で確かめること。文が書いた制限より厳しくないことと、書いた丸め方であること。どちらも無ければ、空。 -/
def ScopeTable.limitNotes (t : ScopeTable) : List String :=
  let ls := t.limitTexts
  (t.even.map (modeNote t.name)).toList ++ if ls.isEmpty then [] else
    ["If the table " ++ t.name ++ " is there before the run, its columns, and the fields and elements inside them, have no stricter limits than the statements creating it write, and exactly the precisions they write: " ++ ", ".intercalate ls ++
      "; no other column, field or element has one."] ++ roundingNotes t.name ((t.cols.map (·.1)).zip t.limits)

/-- The other sentence (`ScopeTable.limitNotes`) lets the real table have looser limits than the statements write. An ALTER of a column that has no length fails when it names one, one that takes NOT NULL away fails when there is
none, and a copy job into a partition fails when a mode or a length of the two tables differs in either direction (observed 2026-12-28, one run each). There the limits have to be the written ones.

意味: 前からあるテーブル `name` の制限が、作成の文が残すもの `limits` と、ちょうど同じであるという前提の文。 -/
def exactNote (name : String) (limits : List String) : String :=
  "If the table " ++ name ++ " is there before the run, its columns, and the fields and elements inside them, have exactly the limits that the statements creating it leave, no less strict either: " ++
    (if limits.isEmpty then "none" else ", ".intercalate limits) ++ "; no other column, field or element has NOT NULL, a length or a precision. Whether BigQuery accepts an ALTER TABLE or a copy job of this node depends on it."

/-- 意味: 列の名前と型を、`n INT64, model STRING` のように並べた文字列。 -/
def columnsText (cs : List (String × Ty)) : String := ", ".intercalate (cs.map fun c => c.1 ++ " " ++ (c.2.sql?.map (·.text)).getD "of another type")

/-- 意味: 文が書いてよい、対象のほかの、前からあるテーブルについて、外で確かめること。在ることと、列と、その制限と、見えないキーと、書く値の丸め方。 -/
def ScopeTable.thereNotes (t : ScopeTable) : List String :=
  ("The table " ++ t.name ++ ", which a statement around the query writes, is there before the run, with exactly the columns of its declaration, in this order: " ++ columnsText t.cols ++
    (if t.limitTexts.isEmpty then "; no column and no field or element inside one has NOT NULL, a length or a precision."
      else "; the columns and the fields and elements inside them have exactly these limits: " ++ ", ".intercalate t.limitTexts ++ ".") ++ " " ++ unseenKeysFact ++ " " ++ unseenKeysMore) ::
    roundingNotes t.name ((t.cols.map (·.1)).zip t.limits)

/-- **What the statements of a node see of the tables around it.**

意味: 最初の文の前に分かっている、対象のほかのテーブル。

* `writes` — 文が書いてよい、前からあるテーブル
* `seen` — 宣言された依存先のテーブルと、その列の名前と型。値の意味を持たない型なら、型は「なし」
* `owed` — ツールが対象を作る文に、設定から書く外部キー。キーの列と、指すテーブル、その列の番号、キーの列の型、指すテーブルの列（`KeyFact.refers`）
* `known` — 最初の文の前から在るかもしれないキーと、そのテーブル。プロジェクトのどれかの文か契約が宣言するもの
* `replacing` — 複製のジョブが、前から在る対象のテーブルの分割を置き換えること（dbt の `copy_partitions`）
* `stands` — このノードより必ず先に終わるほかのノードが作り、残すテーブル
* `opening` — このノードより必ず後に動くほかのノードが作り、前までの実行が残した内容を、このノードが読むテーブル -/
structure Surroundings where
  writes : List ScopeTable := []
  seen : List (String × List (String × Option Ty)) := []
  owed : List (List String × String × List Int × List (Option Core.SqlType) × Option (List (String × Option Core.SqlType))) := []
  known : List (String × TableKey) := []
  stands : List String := []
  opening : List Opening := []
  anytime : List (String × TableKey) := []
  replacing : Bool := false

/-- 意味: 最初の文の前に見えるもの。`existing` は、対象のテーブルが既にあるときの、そのテーブルについて分かっていること。`others` は、対象のほかのテーブルについて分かっていること。そのうち、文が
書いてよいものが宣言のとおりに在ることは、外で確かめる。複製のジョブが、前から在る対象の分割を置き換えるなら、その制限が作成の後とちょうど同じことも確かめる。 -/
def Scope.start (target : String) (existing : Option ScopeTable) (others : Surroundings := {}) : Scope :=
  { target, tables := (existing.map fun x => { x with name := target, made := false, drawn := some x.limitTexts }).toList ++ others.writes, notes := (if others.replacing then existing.toList.map (exactNote target ·.limitTexts) else []) ++ others.writes.flatMap (·.thereNotes), seen := others.seen, owed := others.owed, known := others.known, stands := others.stands, anytime := others.anytime, opening := others.opening }

def Scope.table? (s : Scope) (n : String) : Option ScopeTable := s.tables.find? (·.name == n)

/-- LIKE, COPY and CLONE write no columns, so those of the table that the statement would make are compared.

意味: `CREATE TABLE IF NOT EXISTS` の文 `c` が、前から在るとしたほかのテーブルを、宣言と違う列で作ることの記録。名前の大文字と小文字は区別しない。列は、文が作るはずのテーブルのもので、`LIKE`、`COPY`、`CLONE` では元のテーブルの列。
同じ列か、前から在るとしていないテーブルか、ほかの文なら、無い。 -/
def Scope.unlikeNotes (s : Scope) (c : Command) : List String :=
  let key (cs : List (String × Ty)) := cs.map fun c => (LetterCase.letterKey c.1, c.2)
  match c with
  | .create _ .keep .. | .empty _ .keep .. => c.makes?.toList.flatMap fun x => (s.table? x.1).toList.flatMap fun t => if t.made || x.1 == s.target || key t.cols = key x.2 then [] else
    ["The declaration of the table " ++ x.1 ++ " and a CREATE TABLE IF NOT EXISTS of this node do not agree. Declared: " ++ columnsText t.cols ++ ". The statement would make: " ++ columnsText x.2 ++
      ". Flowtract takes the declared columns: the table is there, and the statement leaves it as it is. Confirm outside which columns the table has; where it is missing, the statement makes one that is not the declared one. Correct the one that is wrong."]
  | _ => []

def Scope.var? (s : Scope) (n : String) : Option ScopeVar := s.vars.find? fun v => variableKey v.name == variableKey n

/-- 意味: いま名前で読める変数。同じ名前で宣言し直す前のものを除く。 -/
def Scope.visible (s : Scope) : List ScopeVar := s.vars.filter fun v => (s.var? v.name).any (·.table == v.table)

/-- 意味: 変数のテーブルの名前。`@` で始まり、テーブルの名前とは重ならない。 -/
def Scope.varTable (s : Scope) (n : String) : String := "@" ++ toString s.job ++ ":" ++ variableKey n

/-- 題名: 変数のテーブルの名前は、どのノードのものも、変数のテーブルの名前として見分けられる

変数:
* `s` — 文の前に見えるもの
* `n` — 変数の名前。`/` も `#` も含まない。例: `k`。含む名前では、変数のテーブルと見分けないことがあり、そのときは、起こりうるエラーを多く数える
* `node` — ノードと、文の番号。例: `mart.sales@1` -/
theorem Scope.varTable_isVariable (s : Scope) {n : String} (h1 : '/' ∉ (variableKey n).toList) (h2 : '#' ∉ (variableKey n).toList) (node : String) :
    Core.isVariable (node ++ "/" ++ s.varTable n) = true := by
  have hd : ∀ c ∈ (toString s.job).toList, c.isDigit = true := fun c hc =>
    Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by simpa [toString, Nat.repr] using hc)
  have hs : ∀ c ∈ '@' :: ((toString s.job).toList ++ ':' :: (variableKey n).toList), (c != '/') = true := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · rcases List.mem_append.1 hc with hc | hc
      · have := hd c hc
        simp only [bne_iff_ne]; rintro rfl; exact absurd this (by decide)
      · rcases List.mem_cons.1 hc with rfl | hc
        · decide
        · simp only [bne_iff_ne]; rintro rfl; exact h1 hc
  have hl : (node ++ "/" ++ s.varTable n).toList = node.toList ++ '/' :: ('@' :: ((toString s.job).toList ++ ':' :: (variableKey n).toList)) := by
    simp [Scope.varTable, String.toList_append]
  have key : ((node ++ "/" ++ s.varTable n).toList.reverse.takeWhile (· != '/')).reverse = '@' :: ((toString s.job).toList ++ ':' :: (variableKey n).toList) := by
    rw [hl, List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos fun c hc => hs c (List.mem_reverse.1 hc)]
    simp
  have ht : ((toString s.job).toList ++ ':' :: (variableKey n).toList).takeWhile Char.isDigit = (toString s.job).toList := by
    rw [List.takeWhile_append_of_pos hd]; simp [show Char.isDigit ':' = false by decide]
  have hr : ((toString s.job).toList ++ ':' :: (variableKey n).toList).dropWhile Char.isDigit = ':' :: (variableKey n).toList := by
    rw [List.dropWhile_append_of_pos hd]; simp [show Char.isDigit ':' = false by decide]
  unfold Core.isVariable
  rw [key]
  simp only [ht, hr]
  simp [h2]

/-- 意味: テーブルが作られた後に見えるもの。 -/
def Scope.withTable (s : Scope) (t : ScopeTable) : Scope :=
  { s with tables := t :: s.tables.filter (·.name != t.name), dropped := s.dropped.filter (· != t.name) }

/-- 意味: テーブルが消された後に見えるもの。 -/
def Scope.without (s : Scope) (n : String) : Scope :=
  { s with tables := s.tables.filter (·.name != n), dropped := n :: s.dropped }

/-- 意味: `Script.nodes` に渡す、スクリプトの前に分かっていること。`base` は、対象の前の内容を持つテーブルの名前。`existing` は、対象が
既にあるかどうか。 -/
def Scope.names (s : Scope) (base : String) : Names :=
  match s.table? s.target with
  | some t => { cur := [(s.target, base)], has := [(s.target, true)], types := [(s.target, t.cols.filterMap (·.2.sql?))], used := [base] }
  | none => { has := [(s.target, false)] }

/-! ## The request -/

/-- 意味: 要求が許す文の種類。 -/
def scriptKinds : List String :=
  ["RESOLVED_QUERY_STMT", "RESOLVED_INSERT_STMT", "RESOLVED_UPDATE_STMT", "RESOLVED_DELETE_STMT", "RESOLVED_MERGE_STMT", "RESOLVED_TRUNCATE_STMT",
    "RESOLVED_CREATE_TABLE_STMT", "RESOLVED_CREATE_TABLE_AS_SELECT_STMT", "RESOLVED_DROP_STMT", "RESOLVED_ASSERT_STMT",
    "RESOLVED_GRANT_STMT", "RESOLVED_REVOKE_STMT", "RESOLVED_ALTER_TABLE_SET_OPTIONS_STMT", "RESOLVED_ALTER_TABLE_STMT", "RESOLVED_ALTER_VIEW_STMT",
    "RESOLVED_CREATE_FUNCTION_STMT", "RESOLVED_CREATE_INDEX_STMT", "RESOLVED_ALTER_INDEX_STMT", "RESOLVED_DROP_INDEX_STMT",
    "RESOLVED_CREATE_EXTERNAL_TABLE_STMT", "RESOLVED_CREATE_MODEL_STMT", "RESOLVED_CREATE_VIEW_STMT",
    "RESOLVED_ALTER_MODEL_STMT", "RESOLVED_ALTER_SCHEMA_STMT", "RESOLVED_ALTER_MATERIALIZED_VIEW_STMT", "RESOLVED_CREATE_SCHEMA_STMT",
    "RESOLVED_EXPORT_MODEL_STMT", "RESOLVED_EXPORT_DATA_STMT"]

/-- 意味: スクリプトの文だけで許す構文。問い合わせには現れない。 -/
def scriptFeatures : List String := ["FEATURE_CREATE_EXTERNAL_TABLE_WITH_PARTITION_COLUMNS", "FEATURE_CREATE_VIEWS_WITH_COLUMN_OPTIONS"]

/-- 意味: スクリプトの文を解析するときの設定。許す文の種類と、`scriptFeatures` だけが違う。 -/
def scriptSettings (s : Analyzer.Settings) : Analyzer.Settings := { s with statementKinds := scriptKinds, features := s.features ++ scriptFeatures }

/-- Puts values behind those of a field. -/
def addField (f : String) (vs : List Val) : List (String × List Val) → List (String × List Val)
  | [] => if vs.isEmpty then [] else [(f, vs)]
  | (g, ws) :: rest => if g = f then (g, ws ++ vs) :: rest else (g, ws) :: addField f vs rest

/-- 意味: カタログの、`path` の中のカタログの項目 `field` に、`entry` を加える。無いカタログは作る。 -/
def catalogWith (field : String) (entry : Msg) : (path : List String) → Msg → Msg
  | [], .mk t fs => .mk t (addField field [.msg entry] fs)
  | p :: ps, .mk t fs =>
    let subs := ((Msg.mk t fs).get? "catalog").getD []
    let here (v : Val) : Bool := match v with
      | .msg c => c.get? "name" == some [.str p]
      | _ => false
    if subs.any here then
      .mk t (fs.map fun (f, vs) => if f = "catalog" then (f, vs.map fun v => match v with
        | .msg c => if here (.msg c) then .msg (catalogWith field entry ps c) else v
        | _ => v) else (f, vs))
    else .mk t (addField "catalog" [.msg (catalogWith field entry ps (.mk "googlesql.SimpleCatalogProto" [("name", [.str p])]))] fs)

/-- A table for the catalog, named `inCatalog` there. -/
def ScopeTable.msg (t : ScopeTable) (inCatalog : String) : Msg :=
  .mk "googlesql.SimpleTableProto"
    [("name", [.str t.name]), ("is_value_table", [.bool false]),
     ("column", t.cols.map fun c => .msg (.mk "googlesql.SimpleColumnProto"
       [("name", [.str c.1]), ("type", [.msg (ty.write c.2)]), ("is_pseudo_column", [.bool false]), ("is_writable_column", [.bool true])])),
     ("name_in_catalog", [.str inCatalog]), ("full_name", [.str t.name])]

/-- A variable for the catalog: a constant of which only the type is said, so that no answer can depend on a value. -/
def ScopeVar.msg (v : ScopeVar) : Msg :=
  .mk "googlesql.SimpleConstantProto" [("name_path", [.str v.name]), ("type", [.msg (ty.write v.type)])]

/-- 意味: カタログに、見えるテーブルと変数と関数を加える。名前が 3 つの部分から成るテーブルと関数は、`Analyzer.catalog` と同じ 2 つの書き方で引ける。関数は、`` `p.d`.f `` の書き方でも引ける。 -/
def Scope.catalog (s : Scope) (cat : Msg) : Msg :=
  let cat := s.tables.foldl (fun c t =>
    let c := catalogWith "table" (t.msg t.name) [] c
    match Analyzer.nameParts? t.name with
    | some (p, d, n) => catalogWith "table" (t.msg n) [p, d] c
    | none => c) cat
  let cat := s.funs.foldl (fun c f =>
    match lastingParts? f.name with
    | some (p, d, n) => catalogWith "custom_function" (f.msg n (routineGroup p d)) [p ++ "." ++ d] (catalogWith "custom_function" (f.msg n (routineGroup p d)) [p, d] c)
    | none => c) cat
  match cat with
  | .mk t fs => .mk t (addField "custom_function" (s.funs.map fun f => .msg f.msg) (addField "constant" ((s.visible.filter (·.name != zoneVariable)).map fun v => .msg v.msg) fs))

/-- 意味: 変数 `names`（小文字の名前）が見えないときに見えるもの。文の答えは、元の `Scope` で読む。 -/
def Scope.hiding (s : Scope) (names : List String) : Scope := { s with vars := s.vars.filter fun v => !names.contains (variableKey v.name) }

/-- 題名: 見えなくした変数は、解析の要求に渡す変数の中に無い

変数:
* `s` — 文の前に見えるもの
* `names` — 見えなくした変数の名前
* `n` — そのうちの 1 つ -/
theorem hidden_unseen {s : Scope} {names : List String} {n : String} (h : variableKey n ∈ names) : (s.hiding names).var? n = none := by
  simp only [Scope.var?, Scope.hiding, List.find?_eq_none, List.mem_filter]
  rintro v ⟨_, hv⟩ hc
  rw [beq_iff_eq.1 hc] at hv
  simp [h] at hv

/-- **The request for a statement of a script.** `request` is the request for its text, made with `scriptSettings`, whose
catalog has the tables the statement reads and which are not in `s.tables` (the inputs and the other nodes).

意味: 1 つの文の解析の要求 `request` に、見えるテーブルと変数と関数を加えたもの。 -/
def Scope.extend (s : Scope) (request : Msg) : Msg :=
  match request with
  | .mk t fs => .mk t (fs.map fun (f, vs) => if f = "simple_catalog" then (f, vs.map fun
      | .msg c => .msg (s.catalog c)
      | v => v) else (f, vs))

/-! ## Variables are tables -/

/-- 意味: 式が、変数を読む `ResolvedConstant` なら、その変数。 -/
def Scope.constant? (s : Scope) (m : Msg) : Option ScopeVar :=
  match m with
  | .mk t [("resolved_constant_node", [.msg c])] =>
    if t = "googlesql.AnyResolvedExprProto" then
      match (oneMsg c "constant").bind (·.get? "name") with
      | some [.str n] => s.var? n
      | _ => none
    else none
  | _ => none

/-- The rule of the table scan of a target. -/
def tableRule : Rule Msg (Head × String × List Nat × String × Unit × Unit) :=
  message "ResolvedTableScanProto"
    (fMsg _ "parent" headRule **
      fMsg _ "table" ((refRule "TableRefProto" (id := fNum _ "serialization_id")).comp
        (Rule.build (fun (n, i) => if i = 0 then .ok n else refuse (.value "TableRefProto" "serialization_id" (toString i) "0"))
          (fun n => (n, 0)) (by
            intro ⟨n, i⟩ b h
            dsimp only at h
            split at h
            · rename_i hc; cases h; rw [hc]
            · cases h))) **
      fNats _ "column_index_list" ** fText _ "alias" ** fOnly _ "read_as_row_type" (.bool false) ** fOnly _ "name_string" (.str ""))

/-- The column of a variable's table. -/
def ScopeVar.col (v : ScopeVar) (id : Nat) : Col := ⟨id, v.table, variableKey v.name, heldIn v.type⟩

/-- 意味: 変数のテーブルの値 `m` から、変数の値を取り出す式。NULL の STRUCT からは、NULL の配列になる。 -/
def ScopeVar.taken (v : ScopeVar) (m : Msg) : Msg := match v.type with
  | .array _ => .mk "googlesql.AnyResolvedExprProto" [("resolved_get_struct_field_node", [.msg (.mk "googlesql.ResolvedGetStructFieldProto"
      [("parent", [.msg (.mk "googlesql.ResolvedExprProto" [("type", [.msg (ty.write v.type)])])]), ("expr", [.msg m]), ("field_idx", [.int 0])])])]
  | _ => m

/-- The read of a variable's table. -/
def ScopeVar.scan (v : ScopeVar) (id : Nat) : Msg :=
  .mk "googlesql.AnyResolvedScanProto" [("resolved_table_scan_node", [.msg (tableRule.write (⟨[v.col id], false, []⟩, v.table, [0], "", (), ()))])]

/-- 意味: 変数の値を読む式。変数のテーブルの、スカラーのサブクエリ。 -/
def ScopeVar.subquery (v : ScopeVar) (id : Nat) : Msg :=
  v.taken (.mk "googlesql.AnyResolvedExprProto" [("resolved_subquery_expr_node", [.msg (.mk "googlesql.ResolvedSubqueryExprProto"
    [("parent", [.msg (.mk "googlesql.ResolvedExprProto" [("type", [.msg (ty.write (heldIn v.type))])])]), ("subquery_type", [.enum "SCALAR"]),
     ("subquery", [.msg (v.scan id)])])])])

/-- A reference to the column of a variable that was joined. -/
def ScopeVar.ref (v : ScopeVar) (id : Nat) : Msg :=
  v.taken (.mk "googlesql.AnyResolvedExprProto" [("resolved_column_ref_node", [.msg (columnRef.write (v.col id, false))])])

/-- The variables that the values read, without those that a subquery in them reads. -/
def Scope.readsOf (s : Scope) (vs : List Val) : List ScopeVar :=
  s.vars.filter fun v => tallyV isScan (fun m => (s.constant? m).any (·.table == v.table)) vs != 0

/-- 意味: 値の中の、並べては変換できないものの数。変数を読む所、サブクエリと、サブクエリになりうる `WITH` の式を数える。 -/
def Scope.load (s : Scope) (vs : List Val) : Nat :=
  tallyV isScan (fun m => (s.constant? m).isSome || ["googlesql.ResolvedSubqueryExprProto", "googlesql.ResolvedWithExprProto"].contains m.type) vs

/-- The columns of a scan, as the answer writes them. -/
def columnsOf : Nat → Msg → List Val
  | 0, _ => []
  | fuel + 1, m =>
    if m.type = "googlesql.ResolvedScanProto" then (m.get? "column_list").getD []
    else match oneMsg m "parent", m with
      | some p, _ => columnsOf fuel p
      | none, .mk _ [(_, [.msg x])] => columnsOf fuel x
      | none, _ => []

/-- **Several variables beside each other, without a join**: one projection for each, which adds the value of a scalar subquery to every row.
A join is an operator that can drop rows, also in the plans an engine may choose: a subquery that holds one, or an outer join below it, may then be met as NULL.
The SQL has no such join: an engine reads a variable as a value.

意味: 走査の行に、変数の値を 1 つずつ、別の射影で足したもの。行は変わらず、変数の列が増えるだけである。結合を使わないので、行が落ちることがない。`n` は、サブクエリの列に使う
最初の番号。

例: `SELECT i < n` の入力は、`i` の値を足した 1 行に、`n` の値を足した 1 行になる。 -/
def addVariables (scan : Msg) : List (ScopeVar × Nat) → Nat → Msg
  | [], _ => scan
  | (v, id) :: rest, n =>
    let value : Msg := .mk "googlesql.AnyResolvedExprProto" [("resolved_subquery_expr_node", [.msg (.mk "googlesql.ResolvedSubqueryExprProto"
      [("parent", [.msg (.mk "googlesql.ResolvedExprProto" [("type", [.msg (ty.write (heldIn v.type))])])]), ("subquery_type", [.enum "SCALAR"]),
       ("subquery", [.msg (v.scan n)])])])]
    let col : Val := .msg (colRule.write (v.col id))
    addVariables (scanMsg "resolved_project_scan_node" "googlesql.ResolvedProjectScanProto" (columnsOf 8 scan ++ [col])
      [("expr_list", [.msg (.mk "googlesql.ResolvedComputedColumnProto" [("column", [col]), ("expr", [.msg value])])]), ("input_scan", [.msg scan])]) rest (n + 1)

/-- 意味: 走査の、行ごとに計算する式の項目と、変数の値を足す入力の項目。結合の条件では、左に足す。左の行は減らず、増えないので、
どの種類の結合でも、条件を満たす組は変わらない。 -/
def rowFields (scan : String) : Option (List String × String) :=
  if scan = "googlesql.ResolvedFilterScanProto" then some (["filter_expr"], "input_scan")
  else if scan = "googlesql.ResolvedProjectScanProto" then some (["expr_list"], "input_scan")
  else if scan = "googlesql.ResolvedAggregateScanBaseProto" then some (["group_by_list", "aggregate_list"], "input_scan")
  else if scan = "googlesql.ResolvedJoinScanProto" then some (["join_expr"], "left_scan")
  else none

/-- 意味: `fields` の式で変数を読む所を、結合した変数の列を読む式に置き換えたもの。読む変数と、その列の番号も返す。 -/
def Scope.refsIn (s : Scope) (fields : String × List Val → Bool) (n : Nat) (fs : List (String × List Val)) : List (String × List Val) × List (ScopeVar × Nat) :=
  let vars := (s.readsOf ((fs.filter fields).flatMap (·.2))).zipIdx n
  let ref : Nat → Msg → Option Msg := fun _ m => (s.constant? m).bind fun v => (vars.find? (·.1.table == v.table)).map fun x => x.1.ref x.2
  (fs.map fun x => if fields x then (x.1, (swapV isScan ref x.2 0).1) else x, vars)

/-- 意味: 走査の 1 つの式の組が、変数を 2 つ以上読むか、変数とサブクエリを並べて使うとき、入力の行に変数の値を 1 つずつ足す（`addVariables`）。結合の条件では、1 つでも
足す。同じ変数を 2 か所で読むときも同じである。 -/
def Scope.addReads (s : Scope) (n : Nat) (m : Msg) : Msg × Nat :=
  match m, rowFields m.type with
  | .mk t fs, some (exprs, input) =>
    let r := s.refsIn (fun x => exprs.contains x.1) n fs
    let many := t == "googlesql.ResolvedJoinScanProto" || 2 ≤ s.load ((fs.filter fun x => exprs.contains x.1).flatMap (·.2))
    match r.2, oneMsg m input with
    | _ :: _, some scan =>
      if many then
        (.mk t (r.1.map fun x => if x.1 = input then (input, [.msg (addVariables scan r.2 (n + r.2.length))]) else x), n + 2 * r.2.length)
      else (m, n)
    | _, _ => (m, n)
  | _, none => (m, n)

/-- 意味: 変数を 2 つ以上読むか、変数とサブクエリを並べて使う式を、`(SELECT 式)` にする。式の値は変わらない。中の走査には、`Scope.addReads` で
変数の値を足せる。`fields` なら、フィールドを並べて書いた STRUCT は、全体でなく、フィールドの式ごとにそうする。 -/
def Scope.ownRow (s : Scope) (fields : Bool) (n : Nat) (e : Msg) : Option Msg := do
  if e.type ≠ "googlesql.AnyResolvedExprProto" || (fields && (oneMsg e "resolved_make_struct_node").isSome) || (s.readsOf [.msg e]).isEmpty || s.load [.msg e] < 2 then none
  let type ← typeOf 8 e
  some (valueOf n type e [] singleRowMsg)

/-- 意味: FROM の無い `SELECT 式, …` の、式の並びを `f` で書き直したもの。ほかの文では「なし」。`n` は、次に使う列の番号。 -/
def onValues (f : List Val → Nat → List Val × Nat) : (stmt : Msg) → (n : Nat) → Option (Msg × Nat)
  | .mk "googlesql.ResolvedQueryStmtProto" fs, n =>
    match fs.lookup "query" with
    | some [.msg (.mk a [("resolved_project_scan_node", [.msg (.mk p ps)])])] =>
      if (oneMsg (.mk p ps) "input_scan").any fun i => (oneMsg i "resolved_single_row_scan_node").isSome then
        let x := f ((ps.lookup "expr_list").getD []) n
        let ps' := ps.map fun g => if g.1 = "expr_list" then (g.1, x.1) else g
        some (.mk "googlesql.ResolvedQueryStmtProto" (fs.map fun g => if g.1 = "query" then (g.1, [.msg (.mk a [("resolved_project_scan_node", [.msg (.mk p ps')])])]) else g), x.2)
      else none
    | _ => none
  | _, _ => none

/-- 意味: `SELECT 式, …` と ASSERT の、式ごとの `Scope.ownRow`。変数に入れる値は、入力が 1 行の問い合わせでなければならないので、式の中の
サブクエリにする。 -/
def Scope.ownRows (s : Scope) (fields : Bool) (n : Nat) (stmt : Msg) : Msg × Nat :=
  if stmt.type = "googlesql.ResolvedAssertStmtProto" then swap isScan (s.ownRow fields) stmt n
  else (onValues (swapV isScan (s.ownRow fields)) stmt n).getD (stmt, n)

/-- An engine may compute a part of the clauses of a MERGE, and of the new values of an UPDATE with FROM, on a row of the table without a row of the source
(`Dml.Ev.mergeCondEarly`). A joined variable would be NULL there, so those expressions read each variable by a subquery.

意味: 文が、テーブルの行ごと（MERGE では、組ごと）に計算する式のうち、変数の値をソースの行に足して読むもの。MERGE では `ON` だけ、FROM のある UPDATE では WHERE だけで、
句と新しい値は、変数をサブクエリで読む。 -/
def stmtFields (stmt : Msg) : String × List Val → Bool :=
  if stmt.type = "googlesql.ResolvedMergeStmtProto" then fun x => x.1 == "merge_expr"
  else if stmt.type = "googlesql.ResolvedUpdateStmtProto" then fun x => x.1 == "where_expr" || (x.1 == "update_item_list" && (stmt.get? "from_scan").isNone)
  else if stmt.type = "googlesql.ResolvedDeleteStmtProto" then fun x => x.1 == "where_expr"
  else if stmt.type = "googlesql.ResolvedInsertStmtProto" then fun x => x.1 == "row_list"
  else fun _ => false

/-- **An answer without variables**, and the variables whose values the rows of the statement's source get.

意味: 文の、変数を読む式を、変数のテーブルを読む式に置き換える。1 つだけ読む式では、スカラーのサブクエリにする。2 つ以上読む式では、
変数の値を、式が読む行に足す。どちらも、変数のテーブルがちょうど 1 行を持つので、元の文と同じ値になる。文のソースの行に足す変数のテーブルと
その列も返す。`apart` なら、FROM の無い `SELECT 式, …` の式は、1 つずつ別に計算する（`layered`）ので、式どうしを並べては数えない。`fields` は、`Scope.ownRow` と同じ。 -/
def Scope.withoutConstants (s : Scope) (apart fields : Bool) (stmt : Msg) : Msg × List (Col × String) :=
  if s.vars.isEmpty then (stmt, [])
  else
    let own := s.ownRows fields (lastColumn stmt + 1) stmt
    let x := (if apart then onValues (rebuildV s.addReads) own.1 own.2 else none).getD (rebuild s.addReads own.1 own.2)
    match x.1 with
    | .mk t fs =>
      let own := stmtFields x.1
      let joins := t == "googlesql.ResolvedMergeStmtProto" || (x.1.get? "from_scan").isSome || 2 ≤ s.load ((fs.filter own).flatMap (·.2))
      let seen := if joins then s.vars.filter fun v => tallyF isScan (fun m => (s.constant? m).any (·.table == v.table)) (fs.filter own) != 0 else []
      let vars := seen.zipIdx x.2
      let ref : Nat → Msg → Option Msg := fun _ m => (s.constant? m).bind fun v => (vars.find? (·.1.table == v.table)).map fun y => y.1.ref y.2
      let fs' := fs.map fun y => if own y then (y.1, (swapV isScan ref y.2 0).1) else y
      ((swap (fun _ => false) (fun n m => (s.constant? m).map (·.subquery n)) (.mk t fs') (x.2 + 2 * vars.length)).1, vars.map fun y => (y.1.col y.2, y.1.table))

/-! ## The rules -/

/-- 意味: 値が `v` のほかには規則が無い項目。書かれているかどうかは結果に残す。

例: 列の `is_hidden` は、書かれていないか `false`。 -/
def fIdle (t f : String) (v : Val) (nd : defaultOf ("googlesql." ++ t) f = none := by decide) (plain : eraseVal v = v := by rfl) : FRule t (Option Unit) :=
  have _ := plain
  (fOpt t f nd).andThen (Rule.opt (vIs t f v))

/-- The texts of a repeated field. -/
def fTexts (t f : String) (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t (List String) :=
  (fMany t f nd).andThen (Rule.list (vStr t f))

/-- The enum values of a repeated field. -/
def fEnums (t f : String) (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t (List String) :=
  (fMany t f nd).andThen (Rule.list (vEnum t f))

/-- 意味: メッセージを、読んだとおりに残す規則。何も断らない。 -/
def keepAll : Rule Msg Kept where
  parse m := .ok ⟨eraseMsg m⟩
  write k := k.msg
  sound m k h := by cases h; rfl

/-- The parts of a target: its scan and what the statement does with its columns. -/
abbrev RawTarget := Head × String × List Nat × String × Unit × Unit

/-- The value for a column: `DEFAULT`, with the type of the column, or an expression. -/
abbrev RawValue := Ty ⊕ Expr

/-- 意味: 列に書く値の型。 -/
def valueType : RawValue → Ty
  | .inl t => t
  | .inr e => e.type

/-- The word DEFAULT. -/
def defaultWord : Rule Msg Ty :=
  oneArm "AnyResolvedExprProto" "resolved_dmldefault_node"
    (message "ResolvedDMLDefaultProto" (fMsg _ "parent" exprBase))

/-- DEFAULT, or an expression. -/
def wordOr (e : Rule Msg Expr) : Rule Msg RawValue where
  parse m := match oneMsg m "resolved_dmldefault_node" with
    | some _ => (defaultWord.parse m).map Sum.inl
    | none => (e.parse m).map Sum.inr
  write
    | .inl t => defaultWord.write t
    | .inr x => e.write x
  sound := by
    intro m v h
    split at h
    · obtain ⟨t, h1, rfl⟩ := map_ok.1 h
      have hs := defaultWord.sound m t h1
      rw [Plain.eq t] at hs
      rw [Plain.eq (Sum.inl t : RawValue)]
      exact hs
    · obtain ⟨x, h1, rfl⟩ := map_ok.1 h
      have hs := e.sound m x h1
      rw [Plain.eq x] at hs
      rw [Plain.eq (Sum.inr x : RawValue)]
      exact hs

/-- The value for a column. -/
def dmlValue (e : Rule Msg Expr) : Rule Msg RawValue := message "ResolvedDMLValueProto" (fMsg _ "value" (wordOr e))

/-- The values of a new row. -/
def rowRule (e : Rule Msg Expr) : Rule Msg (List RawValue) := message "ResolvedInsertRowProto" (fMsgs _ "value_list" (dmlValue e))

/-- A column that is given a value, as an expression, and the value. -/
def updateItem (e : Rule Msg Expr) : Rule Msg (Expr × RawValue) :=
  message "ResolvedUpdateItemProto" (fMsg _ "target" e ** fMsg _ "set_value" (dmlValue e))

/-- One clause of a MERGE. -/
abbrev RawClause := String × Option Expr × String × List Col × Option (List RawValue) × List (Expr × RawValue)

def clauseRule (e : Rule Msg Expr) : Rule Msg RawClause :=
  message "ResolvedMergeWhenProto"
    (fEnum _ "match_type" ** fMsg? _ "match_expr" e ** fEnum _ "action_type" ** fMsgs _ "insert_column_list" colRule **
      fMsg? _ "insert_row" (rowRule e) ** fMsgs _ "update_item_list" (updateItem e))

/-- An option of a new table; its value stays as it is. -/
abbrev RawOption := Option Unit × String × Kept × Option Unit

def optionRule : Rule Msg RawOption :=
  message "ResolvedOptionProto"
    (fIdle _ "qualifier" (.str "") ** fStr _ "name" ** fMsg _ "value" keepAll ** fIdle _ "assignment_op" (.enum "DEFAULT_ASSIGN"))



/-- The parts of a GRANT or REVOKE: the roles, the kind of the object, its name, whom it is about. -/
abbrev RawGrant := List String × List String × List String × List Kept

def grantRule : Rule Msg RawGrant :=
  message "ResolvedGrantOrRevokeStmtProto"
    (fMsgs _ "privilege_list" (message "ResolvedPrivilegeProto" (fStr _ "action_type")) ** fTexts _ "object_type_list" ** fTexts _ "name_path" **
      fMsgs _ "grantee_expr_list" keepAll)

/-- The numbers written with the type of a column. -/
abbrev RawParameters := TypeNumbers

def parametersRule : Rule Msg RawParameters := typeNumbersRule

/-- A default value as it is written, and what it means. -/
abbrev RawDefault := Kept × Default

/-- **The current time in a default value is that of the writing of the row**, not that of the statement: each call is replaced by a function that
gives any value of its type (`FreshFn.writtenTimestamp` and the others). A time zone that is written is left out where it is one that exists, as
the date may be any.

意味: 既定の値の中の、現在の時刻を使う関数の呼び出しを、行が書かれる時点の値を返す関数（`writtenNames`）の呼び出しに置き換えたもの。引数は、
無いか、在るタイムゾーンを書いた文字列だけを受け入れ、取り除く。ほかの引数を持つ呼び出しは、そのまま残る。 -/
def atWriting (e : Rule Msg Expr) (m : Msg) : Msg :=
  (swap (fun _ => false) (fun _ y => match y with
    | .mk t fs => if t != "googlesql.ResolvedFunctionCallBaseProto" then none else
      match (oneMsg y "function").bind (·.get? "name") with
      | some [.str n] => (writtenNames.lookup n).bind fun w =>
        let zone (v : Val) : Bool := match v with
          | .msg a => match e.parse a with
            | .ok (.lit _ (.string z) _ _) => Core.isZone z
            | _ => false
          | _ => false
        if ((y.get? "argument_list").getD []).all zone then
          some (.mk t (fs.filterMap fun x =>
            if x.1 = "argument_list" then none
            else if x.1 = "function" then some (x.1, x.2.map fun v => match v with
              | .msg (.mk u gs) => .msg (.mk u (gs.map fun g => if g.1 = "name" then (g.1, [.str w]) else g))
              | v => v)
            else if x.1 = "signature" then some (x.1, x.2.map fun v => match v with
              | .msg (.mk u gs) => .msg (.mk u (gs.filter (·.1 != "argument")))
              | v => v)
            else some x))
        else none
      | _ => none) m 0).1

/-- 意味: 既定の値の式を、テーブルを定義する文で読む。現在の時刻は、行が書かれる時点の、分からない値とする（`atWriting`）。読めない式、問い合わせや変数や列を読む式は「分からない」とし、理由を残す。ここでは
何も断らない。 -/
def readDefault (e : Rule Msg Expr) (m : Msg) : Default :=
  match oneMsg m "expression" with
  | none => .unknown "the answer does not say its expression"
  | some x =>
    if !queryFree x || tally (fun _ => false) (fun y => ["googlesql.ResolvedColumnRefProto", "googlesql.ResolvedWithExprProto"].contains y.type) x != 0 then
      .unknown "it reads a query, a variable or a column"
    else if !(nowKinds (atWriting e x)).isEmpty then
      .unknown "it uses the current time in a CAST with FORMAT, or with an argument that is no known time zone; BigQuery computes it when the row is written"
    else match e.parse (atWriting e x) with
      | .ok v => .expr ⟨eraseMsg x⟩ v
      | .error r => .unknown ("it is outside the supported range: " ++ r.first.describe)

/-- 題名: 既定の値の式として読めたものは、現在の時刻を、行が書かれる時点の分からない値に置き換えた式を読んだもので、そこに現在の時刻を使う所は残っていない

変数:
* `e` — 式を読む規則
* `m` — 解析器の答えの、既定の値
* `k` — 書かれた式の写し
* `v` — 読んだ式。例: `DEFAULT CURRENT_TIMESTAMP()` では、分からない TIMESTAMP の値 -/
theorem default_written {e : Rule Msg Expr} {m : Msg} {k : Kept} {v : Expr} (h : readDefault e m = .expr k v) :
    ∃ x, oneMsg m "expression" = some x ∧ nowKinds (atWriting e x) = [] ∧ e.parse (atWriting e x) = .ok v := by
  unfold readDefault at h
  split at h
  · cases h
  · rename_i x hx
    split at h
    · cases h
    split at h
    · cases h
    · rename_i hn
      split at h
      · rename_i w hw
        cases h
        exact ⟨x, hx, by simpa using hn, hw⟩
      · cases h

/-- 意味: 既定の値の規則。書かれたものを写しに残し、その意味を添える。 -/
def defaultRule (e : Rule Msg Expr) : Rule Msg RawDefault where
  parse m := .ok (⟨eraseMsg m⟩, readDefault e m)
  write d := d.1.msg
  sound m d h := by cases h; rfl

/-- 意味: 列、または列の中の要素か欄に付いた印。NOT NULL、設定、その中の要素か欄の印（写しのまま）、長さか桁数。 -/
abbrev RawNote := Option Bool × List RawOption × List Kept × Option RawParameters

/-- The notes of a type repeat its structure: one child for the element of an ARRAY, one for every field of a STRUCT in the order of the fields, those at the end left out where
they say nothing (`ResolvedColumnAnnotations` in the resolved_ast.md of the pinned source: "child_list might be truncated"). The children stay as they are here and are read by `insideLimit` with this same rule. -/
def noteRule : Rule Msg RawNote :=
  message "ResolvedColumnAnnotationsProto"
    ((fOpt _ "not_null").andThen (Rule.opt (vBool "ResolvedColumnAnnotationsProto" "not_null")) **
      fMsgs _ "option_list" optionRule ** fMsgs _ "child_list" keepAll ** fMsg? _ "type_parameters" parametersRule)

/-- A column of a new table: name, type, limits, the column itself, and its default value. -/
abbrev RawColumn := String × Ty × Option RawNote × Option Unit × Col × Option RawDefault

def columnFields (e : Rule Msg Expr) : FRule "ResolvedColumnDefinitionProto" RawColumn :=
  fStr _ "name" ** fMsg _ "type" ty **
    fMsg? _ "annotations" noteRule **
    fIdle _ "is_hidden" (.bool false) ** fMsg _ "column" colRule ** fMsg? _ "default_value" (defaultRule e)

def columnRule (e : Rule Msg Expr) : Rule Msg RawColumn := message _ (columnFields e)

/-- The table of LIKE: its name, its number in the catalog, its full name. Without LIKE the answer has an empty message. -/
abbrev RawLike := Option String × Int × Option String

def likeRule : Rule Msg RawLike :=
  message "TableRefProto"
    ((fOpt _ "name").andThen (Rule.opt (vStr "TableRefProto" "name")) ** fNum _ "serialization_id" **
      (fOpt _ "full_name").andThen (Rule.opt (vStr "TableRefProto" "full_name")))

/-- A key as the statement declares it.

意味: 文が宣言するキー。解析器の答えのまま写したもの。

* `primary` — 主キー。列の番号、設定、NOT ENFORCED の印、列の名前
* `foreign` — 外部キー。名前、列の番号、参照するテーブル、その列の番号、照合の仕方、更新と削除のときの動作、強制するかどうか、設定、列 -/
inductive RawKey where
  | primary (places : List Int) (os : List RawOption) (unenforced : Option Bool) (name : Option String) (columns : List String)
  | foreign (name : Option String) (places : List Int) (other : RawLike) (others : List Int) (rules : Option String × Option String × Option String) (enforced : Option Bool)
      (os : List RawOption) (columns : List String)

/-- The integers of a repeated field. -/
def fInts (t f : String) (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t (List Int) :=
  (fMany t f nd).andThen (Rule.list (vInt t f))

def keyTag : RawKey → String
  | .primary .. => "resolved_primary_key_node"
  | .foreign .. => "resolved_foreign_key_node"

/-- 意味: 主キーの写し。列の番号、設定、NOT ENFORCED の印、名前、列の名前。 -/
abbrev RawPrimary := List Int × List RawOption × Option Bool × Option String × List String

def primaryRule : Rule Msg RawPrimary :=
  message "ResolvedPrimaryKeyProto"
    (fInts _ "column_offset_list" ** fMsgs _ "option_list" optionRule ** (fOpt _ "unenforced").andThen (Rule.opt (vBool "ResolvedPrimaryKeyProto" "unenforced")) **
      (fOpt _ "constraint_name").andThen (Rule.opt (vStr "ResolvedPrimaryKeyProto" "constraint_name")) ** fTexts _ "column_name_list")

def keyRule : Rule Msg RawKey :=
  choice "AnyResolvedConstraintProto"
    [arm "resolved_primary_key_node" primaryRule
      (fun (p, o, u, n, c) => .primary p o u n c) (fun | .primary p o u n c => some (p, o, u, n, c) | _ => none) (fun _ => rfl),
     arm "resolved_foreign_key_node"
      (message "ResolvedForeignKeyProto"
        ((fOpt _ "constraint_name").andThen (Rule.opt (vStr "ResolvedForeignKeyProto" "constraint_name")) ** fInts _ "referencing_column_offset_list" ** fMsg _ "referenced_table" likeRule **
          fInts _ "referenced_column_offset_list" **
          ((fOpt _ "match_mode").andThen (Rule.opt (vEnum "ResolvedForeignKeyProto" "match_mode")) ** (fOpt _ "update_action").andThen (Rule.opt (vEnum "ResolvedForeignKeyProto" "update_action")) **
            (fOpt _ "delete_action").andThen (Rule.opt (vEnum "ResolvedForeignKeyProto" "delete_action"))) **
          (fOpt _ "enforced").andThen (Rule.opt (vBool "ResolvedForeignKeyProto" "enforced")) ** fMsgs _ "option_list" optionRule ** fTexts _ "referencing_column_list"))
      (fun (n, p, t, q, r, e, o, c) => .foreign n p t q r e o c) (fun | .foreign n p t q r e o c => some (n, p, t, q, r, e, o, c) | _ => none) (fun _ => rfl)]
    keyTag (fun _ => [])

/-- What an ALTER does. `quiet` is the IF EXISTS or IF NOT EXISTS of the action.

意味: ALTER の操作 1 つを、解析器の答えのまま写したもの。

* `options`、`columnOptions` — テーブル、または列の設定
* `add`、`drop`、`rename` — 列を加える、消す、名前を変える
* `retype` — 列の型を変える。`notes` は、型とともに書かれた、NOT NULL の印と長さの写し
* `dropRequired`、`setDefault`、`dropDefault` — NOT NULL を外す、既定の値を決める、既定の値を消す
* `addKey`、`dropKey` — 主キーか外部キーの宣言を加える、消す。`dropKey` の名前が「なし」なら主キー -/
inductive RawAction where
  | options (os : List RawOption)
  | columnOptions (quiet : Option Bool) (column : String) (os : List RawOption)
  | add (quiet : Option Bool) (column : RawColumn)
  | drop (quiet : Option Bool) (column : String)
  | rename (quiet : Option Bool) (column new : String)
  | retype (quiet : Option Bool) (column : String) (type : Ty) (parameters : Option RawParameters) (notes : Option (Option Bool × Option RawParameters))
  | dropRequired (quiet : Option Bool) (column : String)
  | setDefault (quiet : Option Bool) (column : String) (value : RawDefault)
  | dropDefault (quiet : Option Bool) (column : String)
  | addKey (quiet : Option Bool) (key : RawKey) (table : Option RawLike)
  | dropKey (quiet : Option Bool) (name : Option String)

/-- The column an ALTER COLUMN is about, with IF EXISTS. -/
def columnParent : Rule Msg (Option Bool × String) :=
  message "ResolvedAlterColumnActionProto"
    ((fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedAlterColumnActionProto" "is_if_exists")) ** fStr _ "column")

def columnActionTag : RawAction → String
  | .columnOptions .. => "resolved_alter_column_options_action_node"
  | .dropRequired .. => "resolved_alter_column_drop_not_null_action_node"
  | .retype .. => "resolved_alter_column_set_data_type_action_node"
  | .setDefault .. => "resolved_alter_column_set_default_action_node"
  | .dropDefault .. => "resolved_alter_column_drop_default_action_node"
  | _ => ""

def actionTag : RawAction → String
  | .options _ => "resolved_set_options_action_node"
  | .add .. => "resolved_add_column_action_node"
  | .drop .. => "resolved_drop_column_action_node"
  | .rename .. => "resolved_rename_column_action_node"
  | .addKey .. => "resolved_add_constraint_action_node"
  | .dropKey _ none => "resolved_drop_primary_key_action_node"
  | .dropKey _ (some _) => "resolved_drop_constraint_action_node"
  | _ => "resolved_alter_column_action_node"

/-- The actions of ALTER COLUMN. -/
def columnActionRule (e : Rule Msg Expr) : Rule Msg RawAction :=
  choice "AnyResolvedAlterColumnActionProto"
    [arm "resolved_alter_column_options_action_node"
      (message "ResolvedAlterColumnOptionsActionProto" (fMsg _ "parent" columnParent ** fMsgs _ "option_list" optionRule))
      (fun ((q, c), os) => .columnOptions q c os) (fun | .columnOptions q c os => some ((q, c), os) | _ => none) (fun _ => rfl),
     arm "resolved_alter_column_drop_not_null_action_node"
      (message "ResolvedAlterColumnDropNotNullActionProto" (fMsg _ "parent" columnParent))
      (fun (q, c) => .dropRequired q c) (fun | .dropRequired q c => some (q, c) | _ => none) (fun _ => rfl),
     arm "resolved_alter_column_set_data_type_action_node"
      (message "ResolvedAlterColumnSetDataTypeActionProto"
        (fMsg _ "parent" columnParent ** fMsg _ "updated_type" ty ** fMsg? _ "updated_type_parameters" parametersRule **
          fMsg? _ "updated_annotations" (message "ResolvedColumnAnnotationsProto"
            ((fOpt _ "not_null").andThen (Rule.opt (vBool "ResolvedColumnAnnotationsProto" "not_null")) **
              fMsg? _ "type_parameters" parametersRule))))
      (fun ((q, c), t, p, n) => .retype q c t p n) (fun | .retype q c t p n => some ((q, c), t, p, n) | _ => none) (fun _ => rfl),
     arm "resolved_alter_column_set_default_action_node"
      (message "ResolvedAlterColumnSetDefaultActionProto" (fMsg _ "parent" columnParent ** fMsg _ "default_value" (defaultRule e)))
      (fun ((q, c), d) => .setDefault q c d) (fun | .setDefault q c d => some ((q, c), d) | _ => none) (fun _ => rfl),
     arm "resolved_alter_column_drop_default_action_node"
      (message "ResolvedAlterColumnDropDefaultActionProto" (fMsg _ "parent" columnParent))
      (fun (q, c) => .dropDefault q c) (fun | .dropDefault q c => some (q, c) | _ => none) (fun _ => rfl)]
    columnActionTag (fun _ => [])

def actionRule (e : Rule Msg Expr) : Rule Msg RawAction :=
  choice "AnyResolvedAlterActionProto"
    [arm "resolved_set_options_action_node" (message "ResolvedSetOptionsActionProto" (fMsgs _ "option_list" optionRule))
      (fun os => .options os) (fun | .options os => some os | _ => none) (fun _ => rfl),
     arm "resolved_add_column_action_node"
      (message "ResolvedAddColumnActionProto"
        ((fOpt _ "is_if_not_exists").andThen (Rule.opt (vBool "ResolvedAddColumnActionProto" "is_if_not_exists")) **
          fMsg _ "column_definition" (columnRule e)))
      (fun (q, c) => .add q c) (fun | .add q c => some (q, c) | _ => none) (fun _ => rfl),
     arm "resolved_drop_column_action_node"
      (message "ResolvedDropColumnActionProto"
        ((fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedDropColumnActionProto" "is_if_exists")) ** fStr _ "name"))
      (fun (q, c) => .drop q c) (fun | .drop q c => some (q, c) | _ => none) (fun _ => rfl),
     arm "resolved_rename_column_action_node"
      (message "ResolvedRenameColumnActionProto"
        ((fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedRenameColumnActionProto" "is_if_exists")) ** fStr _ "name" ** fStr _ "new_name"))
      (fun (q, c, n) => .rename q c n) (fun | .rename q c n => some (q, c, n) | _ => none) (fun _ => rfl),
     arm "resolved_add_constraint_action_node"
      (message "ResolvedAddConstraintActionProto"
        ((fOpt _ "is_if_not_exists").andThen (Rule.opt (vBool "ResolvedAddConstraintActionProto" "is_if_not_exists")) ** fMsg _ "constraint" keyRule ** fMsg? _ "table" likeRule))
      (fun (q, k, t) => .addKey q k t) (fun | .addKey q k t => some (q, k, t) | _ => none) (fun _ => rfl),
     arm "resolved_drop_primary_key_action_node"
      (message "ResolvedDropPrimaryKeyActionProto" ((fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedDropPrimaryKeyActionProto" "is_if_exists"))))
      (fun q => .dropKey q none) (fun | .dropKey q none => some q | _ => none) (fun _ => rfl),
     arm "resolved_drop_constraint_action_node"
      (message "ResolvedDropConstraintActionProto"
        ((fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedDropConstraintActionProto" "is_if_exists")) ** fStr _ "name"))
      (fun (q, n) => .dropKey q (some n)) (fun | .dropKey q (some n) => some (q, n) | _ => none) (fun _ => rfl),
     ⟨"resolved_alter_column_action_node", columnActionRule e⟩]
    actionTag (fun _ => [])

/-- The parts of an ALTER: the name, the actions, IF EXISTS. -/
abbrev RawAlter := List String × List RawAction × Option Bool

def alterFields (e : Rule Msg Expr) : FRule "ResolvedAlterObjectStmtProto" RawAlter :=
  fTexts _ "name_path" ** fMsgs _ "alter_action_list" (actionRule e) **
    (fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedAlterObjectStmtProto" "is_if_exists"))

def alterRule (e : Rule Msg Expr) : Rule Msg RawAlter := message _ (alterFields e)

/-- What CREATE TABLE says beside the query; after the columns the primary key. A foreign key is not read (`foreign_key_list`). -/
abbrev RawCreate := (Option Unit × List String × String × String) × List RawOption × List RawColumn × Option RawPrimary × Option Unit × Option RawLike × Option Unit

def createRule (e : Rule Msg Expr) : Rule Msg RawCreate :=
  message "ResolvedCreateTableStmtBaseProto"
    (fMsg _ "parent" (message "ResolvedCreateStatementProto" (fIdle _ "parent" (emptyMsg "ResolvedStatementProto") ** fTexts _ "name_path" ** fEnum _ "create_scope" ** fEnum _ "create_mode")) **
      fMsgs _ "option_list" optionRule ** fMsgs _ "column_definition_list" (columnRule e) ** fMsg? _ "primary_key" primaryRule ** fIdle _ "is_value_table" (.bool false) **
      fMsg? _ "like_table" likeRule ** fIdle _ "collation_name" (emptyMsg "AnyResolvedExprProto"))

/-- What a CREATE VIEW says beside its name, options, columns and query: whether the columns are listed, the text of the query, and whether it is recursive. -/
abbrev RawViewRest := Option Bool × String × Option Unit × Option Unit × Option Unit

/-- **A view is read as the table its query would give**, with the mark that it is one (`RawTable.view`). So every rule for the query of a CREATE TABLE AS holds for that of a view. What
becomes of it, a definition that every reader computes, is decided where the statements of the node are read (`Translate.viewMade`).

意味: CREATE TABLE か CREATE VIEW の答え。宣言、CLONE と COPY の元、分割、クラスタ化、AS の問い合わせ。CREATE VIEW では、問い合わせのところに `RawViewRest` がある。 -/
abbrev RawTable := RawCreate × (Option Scan × Option Scan) × List Kept × List Kept × Option (List (String × Col) × (Option Unit ⊕ RawViewRest) × Scan)

/-- 意味: 文が、テーブルでなく、ビューを作ること。 -/
def RawTable.view (c : RawTable) : Bool := c.2.2.2.2.any (·.2.1.isRight)

/-- The answer for a CREATE TABLE alone. -/
abbrev RawStored := RawCreate × (Option Scan × Option Scan) × List Kept × List Kept × Option (List (String × Col) × Option Unit × Scan)

/-- The answer for a CREATE VIEW alone: name, options, columns, and the query. -/
abbrev RawView := (Option Unit × List String × String × String) × List RawOption × List RawColumn × List (String × Col) × RawViewRest × Scan

def RawStored.table (c : RawStored) : RawTable := (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.map fun q => (q.1, .inl q.2.1, q.2.2))

def RawTable.stored? : RawTable → Option RawStored
  | (c, l, p, k, none) => some (c, l, p, k, none)
  | (c, l, p, k, some (o, .inl u, q)) => some (c, l, p, k, some (o, u, q))
  | _ => none

theorem RawStored.table_stored (c : RawStored) : c.table.stored? = some c := by
  obtain ⟨c, l, p, k, q⟩ := c
  rcases q with _ | ⟨o, u, q⟩ <;> rfl

def RawView.table (v : RawView) : RawTable := ((v.1, v.2.1, v.2.2.1, none, none, none, none), (none, none), [], [], some (v.2.2.2.1, .inr v.2.2.2.2.1, v.2.2.2.2.2))

def RawTable.view? : RawTable → Option RawView
  | ((n, o, c, none, none, none, none), (none, none), [], [], some (out, .inr v, q)) => some (n, o, c, out, v, q)
  | _ => none

/-- The fields stand in the order of the descriptor of the analyzer, which is not the one of `RawView`. -/
def viewRule (e : Rule Msg Expr) (s : Rule Msg Scan) : Rule Msg RawView :=
  (message "ResolvedCreateViewBaseProto"
    (fMsg _ "parent" (message "ResolvedCreateStatementProto" (fIdle _ "parent" (emptyMsg "ResolvedStatementProto") ** fTexts _ "name_path" ** fEnum _ "create_scope" ** fEnum _ "create_mode")) **
      fMsgs _ "option_list" optionRule **
      fMsgs _ "output_column_list" (message "ResolvedOutputColumnProto" (fStr _ "name" ** fMsg _ "column" colRule)) **
      (fOpt _ "has_explicit_columns").andThen (Rule.opt (vBool "ResolvedCreateViewBaseProto" "has_explicit_columns")) ** fMsg _ "query" s ** fStr _ "sql" **
        fIdle _ "sql_security" (.enum "SQL_SECURITY_UNSPECIFIED") ** fIdle _ "is_value_table" (.bool false) ** fIdle _ "recursive" (.bool false) **
      fMsgs _ "column_definition_list" (columnRule e))).comp
    (Rule.build (fun (p, o, out, h, q, t, sec, vt, rc, c) => .ok (p, o, c, out, (h, t, sec, vt, rc), q)) (fun (p, o, c, out, (h, t, sec, vt, rc), q) => (p, o, out, h, q, t, sec, vt, rc, c))
      (by intro ⟨p, o, out, h, q, t, sec, vt, rc, c⟩ b h; cases h; rfl))

/-- The parts of a CREATE TABLE without a query. -/
def createEmpty (e : Rule Msg Expr) (s : Rule Msg Scan) : Rule Msg RawStored :=
  (message "ResolvedCreateTableStmtProto"
    (fMsg _ "parent" (createRule e) ** fMsg? _ "clone_from" s ** fMsg? _ "copy_from" s ** fMsgs _ "partition_by_list" keepAll **
      fMsgs _ "cluster_by_list" keepAll)).comp
    (Rule.build (fun (c, l, o, p, k) => .ok (c, (l, o), p, k, none)) (fun (c, (l, o), p, k, _) => (c, l, o, p, k))
      (by intro ⟨c, l, o, p, k⟩ b h; cases h; rfl))

/-- The answer for a CREATE FUNCTION. The signature and the body stay as they are. The sixth part says that the function is an aggregate function; the ninth has the
aggregates of its body, which are not read: such a function is known by its statement only. -/
abbrev RawFunction := (Option Unit × List String × String × String) × Option Bool × Ty × List String × Kept × Option Bool × String × Option String ×
  List Kept × Option Kept × List RawOption × Option Unit × Option String × Option Unit

def functionRule : Rule Msg RawFunction :=
  message "ResolvedCreateFunctionStmtProto"
    (fMsg _ "parent" (message "ResolvedCreateStatementProto" (fIdle _ "parent" (emptyMsg "ResolvedStatementProto") ** fTexts _ "name_path" **
        fEnum _ "create_scope" ** fEnum _ "create_mode")) **
      (fOpt _ "has_explicit_return_type").andThen (Rule.opt (vBool "ResolvedCreateFunctionStmtProto" "has_explicit_return_type")) **
      fMsg _ "return_type" ty ** fTexts _ "argument_name_list" ** fMsg _ "signature" keepAll **
      (fOpt _ "is_aggregate").andThen (Rule.opt (vBool "ResolvedCreateFunctionStmtProto" "is_aggregate")) **
      fStr _ "language" ** (fOpt _ "code").andThen (Rule.opt (vStr "ResolvedCreateFunctionStmtProto" "code")) **
      fMsgs _ "aggregate_expression_list" keepAll ** fMsg? _ "function_expression" keepAll ** fMsgs _ "option_list" optionRule ** fIdle _ "sql_security" (.enum "SQL_SECURITY_UNSPECIFIED") **
      (fOpt _ "determinism_level").andThen (Rule.opt (vEnum "ResolvedCreateFunctionStmtProto" "determinism_level")) ** fIdle _ "is_remote" (.bool false))

/-- **A statement about an index.** The answers stay as they are; only what the statement names is read out of them (`RawIndex.name`, `RawIndex.table`,
`RawIndex.sort`), because nothing else of it can touch a row: an index is no table, and no statement reads one.

意味: 索引を作る、変える、消す文を、解析器の答えのまま写したもの。 -/
inductive RawIndex where
  | create (k : Kept)
  | alter (k : Kept)
  | drop (k : Kept)

def RawIndex.msg : RawIndex → Msg
  | .create k | .alter k | .drop k => k.msg

/-- 意味: メッセージの項目 `f` にある文字列。 -/
def textsIn (m : Msg) (f : String) : List String := ((m.get? f).getD []).filterMap fun | .str t => some t | _ => none

/-- 意味: 索引の種類。`SEARCH`、`VECTOR`、`AI` のどれか。どれでもなければ「なし」。BigQuery に、ほかの種類の索引は無い。 -/
def RawIndex.sort : RawIndex → Option String
  | .create k =>
    let on (f : String) : Bool := k.msg.get? f == some [.bool true]
    if on "is_search" then some "SEARCH" else if on "is_vector" then some "VECTOR" else if on "is_ai" then some "AI" else none
  | .alter k | .drop k => match k.msg.get? "index_type" with
    | some [.enum "INDEX_SEARCH"] => some "SEARCH"
    | some [.enum "INDEX_VECTOR"] => some "VECTOR"
    | some [.enum "INDEX_AI"] => some "AI"
    | _ => none

/-- 意味: 索引のあるテーブルの名前の部分。 -/
def RawIndex.table (x : RawIndex) : List String := textsIn x.msg "table_name_path"

/-- 意味: 索引の名前の部分。 -/
def RawIndex.name : RawIndex → List String
  | .create k | .alter k => ((oneMsg k.msg "parent").map (textsIn · "name_path")).getD []
  | .drop k => textsIn k.msg "name"

def RawIndex.verb : RawIndex → String
  | .create _ => "CREATE"
  | .alter _ => "ALTER"
  | .drop _ => "DROP"

def createIndexRule : Rule Msg Kept :=
  keep "ResolvedCreateIndexStmtProto" ["parent", "table_name_path", "table_scan", "is_unique", "is_search", "is_vector", "is_ai", "index_all_columns", "index_auto_columns",
    "index_item_list", "storing_expression_list", "partition_by_list", "option_list", "computed_columns_list", "unnest_expressions_list"]

def alterIndexRule : Rule Msg Kept := keep "ResolvedAlterIndexStmtProto" ["parent", "table_name_path", "index_type", "table_scan"]

def dropIndexRule : Rule Msg Kept := keep "ResolvedDropIndexStmtProto" ["parent", "is_if_exists", "name", "table_name_path", "index_type"]

/-- What every CREATE says first: its name, its scope, its mode. -/
abbrev RawNamed := Option Unit × List String × String × String

def namedFields : FRule "ResolvedCreateStatementProto" RawNamed :=
  fIdle _ "parent" (emptyMsg "ResolvedStatementProto") ** fTexts _ "name_path" ** fEnum _ "create_scope" ** fEnum _ "create_mode"

def namedRule : Rule Msg RawNamed := message _ namedFields

/-- The answer for a CREATE EXTERNAL TABLE: name, options, columns, connection, and the columns of WITH PARTITION COLUMNS. -/
abbrev RawFiles := RawNamed × List RawOption × List RawColumn × Option Unit × Option RawLike × Option Unit × Option Kept × Option (List RawColumn)

def filesBaseFields (e : Rule Msg Expr) : FRule "ResolvedCreateTableStmtBaseProto" (RawNamed × List RawOption × List RawColumn × Option Unit × Option RawLike × Option Unit × Option Kept) :=
  fMsg _ "parent" namedRule ** fMsgs _ "option_list" optionRule ** fMsgs _ "column_definition_list" (columnRule e) ** fIdle _ "is_value_table" (.bool false) **
    fMsg? _ "like_table" likeRule ** fIdle _ "collation_name" (emptyMsg "AnyResolvedExprProto") ** fMsg? _ "connection_list" keepAll

def partColumnFields (e : Rule Msg Expr) : FRule "ResolvedWithPartitionColumnsProto" (List RawColumn) := fMsgs _ "column_definition_list" (columnRule e)

def filesFields (e : Rule Msg Expr) : FRule "ResolvedCreateExternalTableStmtProto" ((RawNamed × List RawOption × List RawColumn × Option Unit × Option RawLike × Option Unit × Option Kept) × Option (List RawColumn)) :=
  fMsg _ "parent" (message _ (filesBaseFields e)) ** fMsg? _ "with_partition_columns" (message _ (partColumnFields e))

def filesRule (e : Rule Msg Expr) : Rule Msg RawFiles :=
  (message _ (filesFields e)).comp
    (Rule.build (fun ((n, o, c, v, l, t, k), p) => .ok (n, o, c, v, l, t, k, p)) (fun (n, o, c, v, l, t, k, p) => ((n, o, c, v, l, t, k), p))
      (by intro ⟨⟨n, o, c, v, l, t, k⟩, p⟩ b h; cases h; rfl))

/-- The answer for a CREATE MODEL: name, options, the columns and the query of AS, several named queries, TRANSFORM, whether it is remote, connection, and
the columns of INPUT and OUTPUT. -/
abbrev RawModel := RawNamed × List RawOption × List (String × Col) × Option Scan × List Kept × (List Kept × List Kept × List Kept × List Kept) × Option Bool × Option Kept × List Kept × List Kept

/-- The fields in the order of the descriptor of the analyzer: the columns of INPUT and OUTPUT come before REMOTE and the connection. -/
def modelFields (s : Rule Msg Scan) : FRule "ResolvedCreateModelStmtProto"
    (RawNamed × List RawOption × List (String × Col) × Option Scan × List Kept × (List Kept × List Kept × List Kept × List Kept) × List Kept × List Kept × Option Bool × Option Kept) :=
  fMsg _ "parent" namedRule ** fMsgs _ "option_list" optionRule ** fMsgs _ "output_column_list" (message "ResolvedOutputColumnProto" (fStr _ "name" ** fMsg _ "column" colRule)) **
    fMsg? _ "query" s ** fMsgs _ "aliased_query_list" keepAll **
    (fMsgs _ "transform_input_column_list" keepAll ** fMsgs _ "transform_list" keepAll ** fMsgs _ "transform_output_column_list" keepAll **
      fMsgs _ "transform_analytic_function_group_list" keepAll) **
    fMsgs _ "input_column_definition_list" keepAll ** fMsgs _ "output_column_definition_list" keepAll **
    (fOpt _ "is_remote").andThen (Rule.opt (vBool "ResolvedCreateModelStmtProto" "is_remote")) ** fMsg? _ "connection_list" keepAll

def modelRule (s : Rule Msg Scan) : Rule Msg RawModel :=
  (message _ (modelFields s)).comp
    (Rule.build (fun (n, o, c, q, a, t, i, u, r, k) => .ok (n, o, c, q, a, t, r, k, i, u)) (fun (n, o, c, q, a, t, r, k, i, u) => (n, o, c, q, a, t, i, u, r, k))
      (by intro ⟨n, o, c, q, a, t, i, u, r, k⟩ b h; cases h; rfl))

/-- 意味: テーブルでなく、保存した行を持たないものを作る文を、解析器の答えのまま写したもの。 -/
inductive RawObject where
  | files (c : RawFiles)
  | model (c : RawModel)

/-- 意味: 設定だけを変えてよい、テーブルでもビューでもないものの種類。モデル、データセット、マテリアライズドビュー。 -/
inductive AsideKind where
  | model
  | schema
  | cached
  deriving DecidableEq, Repr

def AsideKind.said : AsideKind → String
  | .model => "MODEL"
  | .schema => "SCHEMA"
  | .cached => "MATERIALIZED VIEW"

/-- The answer for a CREATE SCHEMA: name and options. A default collation is not accepted by the analyzer (`fIdle`). -/
abbrev RawSchema := (RawNamed × List RawOption) × Option Unit

/-- The answer for an EXPORT MODEL: name, connection, options. -/
abbrev RawModelExport := List String × Option Kept × List RawOption

/-- The answer for an EXPORT DATA: connection, options, the columns and the query. -/
abbrev RawDataExport := Option Kept × List RawOption × List (String × Col) × Option Unit × Scan

/-- **A statement that touches no row and no column of a table**, and makes nothing that a query reads: the settings of a model, a dataset or a materialized view, a new
dataset, and what is written outside the tables.

意味: テーブルの行にも列にも、問い合わせが読むものにも関わらない文を、解析器の答えのまま写したもの。 -/
inductive RawAside where
  | alter (kind : AsideKind) (a : RawAlter)
  | schema (c : RawSchema)
  | model (c : RawModelExport)
  | data (c : RawDataExport)

def schemaBaseFields : FRule "ResolvedCreateSchemaStmtBaseProto" (RawNamed × List RawOption) := fMsg _ "parent" namedRule ** fMsgs _ "option_list" optionRule

def schemaFields : FRule "ResolvedCreateSchemaStmtProto" RawSchema :=
  fMsg _ "parent" (message _ schemaBaseFields) ** fIdle _ "collation_name" (emptyMsg "AnyResolvedExprProto")

def schemaRule : Rule Msg RawSchema := oneArm "AnyResolvedCreateSchemaStmtBaseProto" "resolved_create_schema_stmt_node" (message _ schemaFields)

def modelExportRule : Rule Msg RawModelExport :=
  message "ResolvedExportModelStmtProto" (fTexts _ "model_name_path" ** fMsg? _ "connection_list" keepAll ** fMsgs _ "option_list" optionRule)

def dataExportRule (s : Rule Msg Scan) : Rule Msg RawDataExport :=
  message "ResolvedExportDataStmtProto"
    (fMsg? _ "connection_list" keepAll ** fMsgs _ "option_list" optionRule **
      fMsgs _ "output_column_list" (message "ResolvedOutputColumnProto" (fStr _ "name" ** fMsg _ "column" colRule)) ** fIdle _ "is_value_table" (.bool false) ** fMsg _ "query" s)

/-- The answer for a DROP: the kind of the object, IF EXISTS, its name, and a mode that BigQuery does not have. -/
def dropFields : FRule "ResolvedDropStmtProto" (String × Option Bool × List String × Option Unit) :=
  fStr _ "object_type" ** (fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedDropStmtProto" "is_if_exists")) **
    fTexts _ "name_path" ** fIdle _ "drop_mode" (.enum "DROP_MODE_UNSPECIFIED")

/-! ### Every field of the statements about external tables, models and datasets -/

/-- 意味: 外部テーブル、モデル、データセットの文の項目 1 つを、Flowtract がどう扱うか。

* `read` — 文の意味に入る
* `asked` — モデルに入らない。文についての前提の文が、外で確かめることとして挙げる
* `plain` — 文に書かれていれば（既定のほかの値なら）、断る -/
inductive FieldRole where
  | read
  | asked
  | plain
  deriving DecidableEq, Repr

/-- **Every field of the answers for these statements, with what becomes of it.** A field that is not here is refused (`message_named`), and the build compares the list with the rules that read the answers
(`fieldUses_named`): a field that a rule begins to read without a line here ends the build.

意味: 解析器の答えのメッセージの型と、その項目と、扱い。 -/
def fieldUses : List (String × List (String × FieldRole)) :=
  [("ResolvedCreateStatementProto", [("parent", .plain), ("name_path", .read), ("create_scope", .plain), ("create_mode", .read)]),
   ("ResolvedCreateTableStmtBaseProto", [("parent", .read), ("option_list", .read), ("column_definition_list", .read), ("is_value_table", .plain), ("like_table", .plain), ("collation_name", .plain), ("connection_list", .asked)]),
   ("ResolvedWithPartitionColumnsProto", [("column_definition_list", .read)]),
   ("ResolvedColumnDefinitionProto", [("name", .read), ("type", .read), ("annotations", .read), ("is_hidden", .plain), ("column", .read), ("default_value", .plain)]),
   ("ResolvedCreateExternalTableStmtProto", [("parent", .read), ("with_partition_columns", .read)]),
   ("ResolvedCreateModelStmtProto", [("parent", .read), ("option_list", .read), ("output_column_list", .read), ("query", .read), ("aliased_query_list", .plain),
     ("transform_input_column_list", .asked), ("transform_list", .asked), ("transform_output_column_list", .asked), ("transform_analytic_function_group_list", .asked),
     ("input_column_definition_list", .asked), ("output_column_definition_list", .asked), ("is_remote", .asked), ("connection_list", .asked)]),
   ("ResolvedCreateSchemaStmtBaseProto", [("parent", .read), ("option_list", .read)]),
   ("ResolvedCreateSchemaStmtProto", [("parent", .read), ("collation_name", .plain)]),
   ("ResolvedAlterObjectStmtProto", [("name_path", .read), ("alter_action_list", .read), ("is_if_exists", .read)]),
   ("ResolvedDropStmtProto", [("object_type", .read), ("is_if_exists", .read), ("name_path", .read), ("drop_mode", .plain)])]

/-- 意味: 解析器の答えのメッセージの型と、読む規則（`filesRule`、`modelRule`、`schemaRule`、`alterRule`、DROP の規則）が名前を挙げる項目。 -/
def ruleFields (e : Rule Msg Expr) (s : Rule Msg Scan) : List (String × List String) :=
  [("ResolvedCreateStatementProto", namedFields.names), ("ResolvedCreateTableStmtBaseProto", (filesBaseFields e).names), ("ResolvedWithPartitionColumnsProto", (partColumnFields e).names),
   ("ResolvedColumnDefinitionProto", (columnFields e).names), ("ResolvedCreateExternalTableStmtProto", (filesFields e).names), ("ResolvedCreateModelStmtProto", (modelFields s).names),
   ("ResolvedCreateSchemaStmtBaseProto", schemaBaseFields.names), ("ResolvedCreateSchemaStmtProto", schemaFields.names), ("ResolvedAlterObjectStmtProto", (alterFields e).names),
   ("ResolvedDropStmtProto", dropFields.names)]

/-- 題名: 外部テーブル、モデル、データセットの文を読む規則の項目は、扱いを決めた一覧（`fieldUses`）の項目と、ちょうど同じである -/
theorem fieldUses_named (e : Rule Msg Expr) (s : Rule Msg Scan) : ruleFields e s = fieldUses.map fun x => (x.1, x.2.map (·.1)) := rfl

/-- 題名: メッセージの規則が読むのは、規則が名前を挙げる項目だけを持つメッセージである。ほかの項目があれば断る

変数:
* `t`、`f` — メッセージの型と、その項目の規則
* `m`、`b` — 解析器の答えのメッセージと、読んだ結果 -/
theorem message_named {β : Type} [Erase β] {t : String} {f : FRule t β} {ho : Analyzer.placed t f.names = true} {m : Msg} {b : β} (h : (message t f ho).parse m = .ok b) : ∀ x ∈ m.fields, x.1 ∈ f.names := by
  unfold message at h
  dsimp only at h
  split at h
  · cases h
  · intro x hx
    have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 (withReasons_ok.1 h).1) x hx
    simpa using this

/-- 意味: 解析器の答えを、そのまま写した文。文の意味に使わない項目も残す。 -/
inductive RawStmt where
  | query (s : Stmt)
  | insert (t : RawTarget) (mode : String) (cols : List Col) (query : Option Scan) (out : List Col) (rows : List (List RawValue)) (access : List String)
  | update (t : RawTarget) (access : List String) (cond : Expr) (items : List (Expr × RawValue)) (source : Option Scan)
  | delete (t : RawTarget) (access : List String) (cond : Expr)
  | merge (t : RawTarget) (access : List String) (source : Scan) (on : Expr) (clauses : List RawClause)
  | truncate (t : RawTarget)
  | create (c : RawTable)
  | function (f : RawFunction)
  | drop (object : String) (quiet : Option Bool) (path : List String) (mode : Option Unit)
  | assert (e : Expr) (description : Option String)
  | access (revoke : Bool) (g : RawGrant)
  | alter (view : Bool) (a : RawAlter)
  | options (path : List String) (options : List RawOption) (quiet : Option Bool)
  | index (x : RawIndex)
  | unstored (x : RawObject)
  | aside (x : RawAside)

def rawTag : RawStmt → String
  | .query _ => "resolved_query_stmt_node"
  | .insert .. => "resolved_insert_stmt_node"
  | .update .. => "resolved_update_stmt_node"
  | .delete .. => "resolved_delete_stmt_node"
  | .merge .. => "resolved_merge_stmt_node"
  | .truncate _ => "resolved_truncate_stmt_node"
  | .create _ | .function _ => "resolved_create_statement_node"
  | .drop .. => "resolved_drop_stmt_node"
  | .assert .. => "resolved_assert_stmt_node"
  | .access .. => "resolved_grant_or_revoke_stmt_node"
  | .alter .. => "resolved_alter_object_stmt_node"
  | .options .. => "resolved_alter_table_set_options_stmt_node"
  | .index (.create _) | .unstored _ | .aside (.schema _) => "resolved_create_statement_node"
  | .index (.alter _) | .aside (.alter ..) => "resolved_alter_object_stmt_node"
  | .aside (.model _) => "resolved_export_model_stmt_node"
  | .aside (.data _) => "resolved_export_data_stmt_node"
  | .index (.drop _) => "resolved_drop_index_stmt_node"

/-- A GRANT, or a REVOKE (`true`). -/
def accessRule : Rule Msg (Bool × RawGrant) :=
  choice "AnyResolvedGrantOrRevokeStmtProto"
    [arm "resolved_grant_stmt_node" (message "ResolvedGrantStmtProto" (fMsg _ "parent" grantRule)) (fun v => (false, v)) (fun | (false, v) => some v | _ => none) (fun _ => rfl),
     arm "resolved_revoke_stmt_node" (message "ResolvedRevokeStmtProto" (fMsg _ "parent" grantRule)) (fun v => (true, v)) (fun | (true, v) => some v | _ => none) (fun _ => rfl)]
    (fun v => if v.1 then "resolved_revoke_stmt_node" else "resolved_grant_stmt_node") (fun _ => [])

/-- An ALTER of a table, of a view (`true`), of an index, or of something else that has settings only. -/
def alterObject (e : Rule Msg Expr) : Rule Msg ((Bool × RawAlter) ⊕ Kept ⊕ AsideKind × RawAlter) :=
  choice "AnyResolvedAlterObjectStmtProto"
    [arm "resolved_alter_table_stmt_node" (message "ResolvedAlterTableStmtProto" (fMsg _ "parent" (alterRule e))) (fun v => .inl (false, v)) (fun | .inl (false, v) => some v | _ => none) (fun _ => rfl),
     arm "resolved_alter_view_stmt_node" (message "ResolvedAlterViewStmtProto" (fMsg _ "parent" (alterRule e))) (fun v => .inl (true, v)) (fun | .inl (true, v) => some v | _ => none) (fun _ => rfl),
     arm "resolved_alter_index_stmt_node" alterIndexRule (fun k => .inr (.inl k)) (fun | .inr (.inl k) => some k | _ => none) (fun _ => rfl),
     arm "resolved_alter_model_stmt_node" (message "ResolvedAlterModelStmtProto" (fMsg _ "parent" (alterRule e))) (fun v => .inr (.inr (.model, v)))
      (fun | .inr (.inr (.model, v)) => some v | _ => none) (fun _ => rfl),
     arm "resolved_alter_schema_stmt_node" (message "ResolvedAlterSchemaStmtProto" (fMsg _ "parent" (alterRule e))) (fun v => .inr (.inr (.schema, v)))
      (fun | .inr (.inr (.schema, v)) => some v | _ => none) (fun _ => rfl),
     arm "resolved_alter_materialized_view_stmt_node" (message "ResolvedAlterMaterializedViewStmtProto" (fMsg _ "parent" (alterRule e))) (fun v => .inr (.inr (.cached, v)))
      (fun | .inr (.inr (.cached, v)) => some v | _ => none) (fun _ => rfl)]
    (fun | .inl (true, _) => "resolved_alter_view_stmt_node" | .inl (false, _) => "resolved_alter_table_stmt_node" | .inr (.inl _) => "resolved_alter_index_stmt_node" | .inr (.inr (.model, _)) => "resolved_alter_model_stmt_node" | .inr (.inr (.schema, _)) => "resolved_alter_schema_stmt_node" | .inr (.inr (.cached, _)) => "resolved_alter_materialized_view_stmt_node") (fun _ => [])

def createStatement (e : Rule Msg Expr) (s : Rule Msg Scan) : Rule Msg ((RawTable ⊕ RawObject) ⊕ RawFunction ⊕ Kept ⊕ RawSchema) :=
  choice "AnyResolvedCreateStatementProto"
    [arm "resolved_create_table_stmt_base_node" (createTable e s) (fun | .inl c => .inl (.inl c.table) | .inr f => .inl (.inr (.files f)))
      (fun | .inl (.inl c) => c.stored?.map .inl | .inl (.inr (.files f)) => some (.inr f) | _ => none) (fun c => by rcases c with c | c; exact congrArg (Option.map _) c.table_stored; rfl),
     arm "resolved_create_view_base_node" (oneArm "AnyResolvedCreateViewBaseProto" "resolved_create_view_stmt_node" (message "ResolvedCreateViewStmtProto" (fMsg _ "parent" (viewRule e s))))
      (fun v => .inl (.inl v.table)) (fun | .inl (.inl c) => c.view? | _ => none) (fun _ => rfl),
     arm "resolved_create_model_stmt_node" (modelRule s) (fun m => .inl (.inr (.model m))) (fun | .inl (.inr (.model m)) => some m | _ => none) (fun _ => rfl),
     arm "resolved_create_function_stmt_node" functionRule (fun f => .inr (.inl f)) (fun | .inr (.inl f) => some f | _ => none) (fun _ => rfl),
     arm "resolved_create_index_stmt_node" createIndexRule (fun k => .inr (.inr (.inl k))) (fun | .inr (.inr (.inl k)) => some k | _ => none) (fun _ => rfl),
     arm "resolved_create_schema_stmt_base_node" schemaRule (fun c => .inr (.inr (.inr c))) (fun | .inr (.inr (.inr c)) => some c | _ => none) (fun _ => rfl)]
    (fun | .inl (.inr (.model _)) => "resolved_create_model_stmt_node" | .inl (.inl c) => if c.view then "resolved_create_view_base_node" else "resolved_create_table_stmt_base_node" | .inl _ => "resolved_create_table_stmt_base_node" | .inr (.inl _) => "resolved_create_function_stmt_node" | .inr (.inr (.inl _)) => "resolved_create_index_stmt_node" | .inr (.inr (.inr _)) => "resolved_create_schema_stmt_base_node") (fun _ => [])
where
  createTable (e : Rule Msg Expr) (s : Rule Msg Scan) : Rule Msg (RawStored ⊕ RawFiles) :=
    choice "AnyResolvedCreateTableStmtBaseProto"
      [arm "resolved_create_table_stmt_node" (createEmpty e s) .inl (fun | .inl c => some c | _ => none) (fun _ => rfl),
       arm "resolved_create_table_as_select_stmt_base_node"
        (oneArm "AnyResolvedCreateTableAsSelectStmtBaseProto" "resolved_create_table_as_select_stmt_node" (createAs e s)) .inl (fun | .inl c => some c | _ => none) (fun _ => rfl),
       arm "resolved_create_external_table_stmt_node" (filesRule e) .inr (fun | .inr c => some c | _ => none) (fun _ => rfl)]
      (fun | .inr _ => "resolved_create_external_table_stmt_node" | .inl c => if c.2.2.2.2.isSome then "resolved_create_table_as_select_stmt_base_node" else "resolved_create_table_stmt_node")
      (fun _ => [])
  createAs (e : Rule Msg Expr) (s : Rule Msg Scan) : Rule Msg RawStored :=
    message "ResolvedCreateTableAsSelectStmtProto" (fMsg _ "parent" (asBase e s))
  asBase (e : Rule Msg Expr) (s : Rule Msg Scan) : Rule Msg RawStored :=
    (message "ResolvedCreateTableAsSelectStmtBaseProto"
      (fMsg _ "parent" (createRule e) ** fMsgs _ "partition_by_list" keepAll ** fMsgs _ "cluster_by_list" keepAll **
        fMsgs _ "output_column_list" (message "ResolvedOutputColumnProto" (fStr _ "name" ** fMsg _ "column" colRule)) **
        fMsg _ "query" s)).comp
      (Rule.build (fun (c, p, k, o, q) => .ok (c, (none, none), p, k, some (o, none, q))) (fun (c, _, p, k, q) => (c, p, k, (q.map (·.1)).getD [], (q.map (·.2.2)).getD default))
        (by intro ⟨c, p, k, o, q⟩ b h; cases h; rfl))

/-- 意味: スクリプトの文の答え（`AnalyzeResponse`）の規則。 -/
@[irreducible] def rawRule (env : Env) : Rule Msg RawStmt :=
  let (e₀, s₀) := rules env Proto.maxDepth
  let e := e₀.comp (againExprRule env.varies)
  let s := s₀.comp (againScanRule env.varies)
  message "local_service.AnalyzeResponse" (fMsg _ "resolved_statement"
    (choice "AnyResolvedStatementProto"
      [arm "resolved_query_stmt_node"
        (message "ResolvedQueryStmtProto"
          (fMsgs _ "output_column_list" (message "ResolvedOutputColumnProto" (fStr _ "name" ** fMsg _ "column" colRule)) **
            fOnly _ "is_value_table" (.bool false) ** fMsg _ "query" s))
        (fun (o, _, q) => .query ⟨o, q, false⟩) (fun | .query q => some (q.output, (), q.scan) | _ => none) (fun _ => rfl),
      arm "resolved_insert_stmt_node"
        (message "ResolvedInsertStmtProto"
          (fMsg _ "table_scan" tableRule ** fEnum _ "insert_mode" ** fMsgs _ "insert_column_list" colRule ** fMsg? _ "query" s **
            fMsgs _ "query_output_column_list" colRule ** fMsgs _ "row_list" (rowRule e) ** fEnums _ "column_access_list"))
        (fun (t, m, c, q, o, r, a) => .insert t m c q o r a)
        (fun | .insert t m c q o r a => some (t, m, c, q, o, r, a) | _ => none) (fun _ => rfl),
      arm "resolved_update_stmt_node"
        (message "ResolvedUpdateStmtProto"
          (fMsg _ "table_scan" tableRule ** fEnums _ "column_access_list" ** fMsg _ "where_expr" e **
            fMsgs _ "update_item_list" (updateItem e) ** fMsg? _ "from_scan" s))
        (fun (t, a, w, i, f) => .update t a w i f) (fun | .update t a w i f => some (t, a, w, i, f) | _ => none) (fun _ => rfl),
      arm "resolved_delete_stmt_node"
        (message "ResolvedDeleteStmtProto" (fMsg _ "table_scan" tableRule ** fEnums _ "column_access_list" ** fMsg _ "where_expr" e))
        (fun (t, a, w) => .delete t a w) (fun | .delete t a w => some (t, a, w) | _ => none) (fun _ => rfl),
      arm "resolved_merge_stmt_node"
        (message "ResolvedMergeStmtProto"
          (fMsg _ "table_scan" tableRule ** fEnums _ "column_access_list" ** fMsg _ "from_scan" s ** fMsg _ "merge_expr" e **
            fMsgs _ "when_clause_list" (clauseRule e)))
        (fun (t, a, s, o, c) => .merge t a s o c) (fun | .merge t a s o c => some (t, a, s, o, c) | _ => none) (fun _ => rfl),
      arm "resolved_truncate_stmt_node"
        (message "ResolvedTruncateStmtProto" (fMsg _ "table_scan" tableRule))
        (fun t => .truncate t) (fun | .truncate t => some t | _ => none) (fun _ => rfl),
      arm "resolved_create_statement_node" (createStatement e s)
        (fun | .inl (.inl c) => .create c | .inl (.inr o) => .unstored o | .inr (.inl f) => .function f | .inr (.inr (.inl k)) => .index (.create k) | .inr (.inr (.inr c)) => .aside (.schema c))
        (fun | .create c => some (.inl (.inl c)) | .unstored o => some (.inl (.inr o)) | .function f => some (.inr (.inl f)) | .index (.create k) => some (.inr (.inr (.inl k))) | .aside (.schema c) => some (.inr (.inr (.inr c))) | _ => none)
        (fun c => by rcases c with (c | c) | c | c | c <;> rfl),
      arm "resolved_drop_stmt_node"
        (message _ dropFields)
        (fun (o, q, p, m) => .drop o q p m) (fun | .drop o q p m => some (o, q, p, m) | _ => none) (fun _ => rfl),
      arm "resolved_assert_stmt_node"
        (message "ResolvedAssertStmtProto"
          (fMsg _ "expression" e ** (fOpt _ "description").andThen (Rule.opt (vStr "ResolvedAssertStmtProto" "description"))))
        (fun (x, d) => .assert x d) (fun | .assert x d => some (x, d) | _ => none) (fun _ => rfl),
      arm "resolved_grant_or_revoke_stmt_node"
        accessRule
        (fun (r, g) => .access r g) (fun | .access r g => some (r, g) | _ => none) (fun _ => rfl),
      arm "resolved_alter_object_stmt_node"
        (alterObject e)
        (fun | .inl (v, a) => .alter v a | .inr (.inl k) => .index (.alter k) | .inr (.inr (k, a)) => .aside (.alter k a))
        (fun | .alter v a => some (.inl (v, a)) | .index (.alter k) => some (.inr (.inl k)) | .aside (.alter k a) => some (.inr (.inr (k, a))) | _ => none)
        (fun c => by rcases c with c | c | c <;> rfl),
      arm "resolved_export_model_stmt_node" modelExportRule (fun c => .aside (.model c)) (fun | .aside (.model c) => some c | _ => none) (fun _ => rfl),
      arm "resolved_export_data_stmt_node" (dataExportRule s) (fun c => .aside (.data c)) (fun | .aside (.data c) => some c | _ => none) (fun _ => rfl),
      arm "resolved_drop_index_stmt_node" dropIndexRule (fun k => .index (.drop k)) (fun | .index (.drop k) => some k | _ => none) (fun _ => rfl),
      arm "resolved_alter_table_set_options_stmt_node"
        (message "ResolvedAlterTableSetOptionsStmtProto" (fTexts _ "name_path" ** fMsgs _ "option_list" optionRule **
          (fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedAlterTableSetOptionsStmtProto" "is_if_exists"))))
        (fun (p, o, q) => .options p o q) (fun | .options p o q => some (p, o, q) | _ => none) (fun _ => rfl)]
      rawTag (inside (reasonsOf env e₀ s₀))))

/-! ## The commands -/

/-- 意味: 文を断る。 -/
def notCovered {α : Type} (what found expected : String) : V α := refuse (.value "script" what found expected)

/-- 意味: 名前の部分の並びを、`.` でつないだ 1 つの名前にしたもの。 -/
def pathName (ps : List String) : String := ".".intercalate ps

/-- 意味: `e` の値を小数点以下 `s` 桁に、ちょうど中間なら偶数の側へ丸める式。`ROUND(e, s, 'ROUND_HALF_EVEN')` と同じ。 -/
def roundedToEven (t : Ty) (e : Expr) (s : Int) : Expr :=
  writtenCall "GoogleSQL:round" t
    [e, typeNumber s, .lit (.enum "googlesql.functions.RoundingMode" "googlesql/public/functions/rounding_mode.proto") (.enum roundHalfEven) false 0] false

/-- **What a column with a precision stores.** A value that has been rounded to even has no digit left that the second rounding could
look at, so the order of the two calls gives the mode that is written.

意味: 型が `t` の列に書く値の式。NUMERIC(P, S) と BIGNUMERIC(P, S) の列では、小数点以下 S 桁に丸め、P 桁に収まらなければエラーになる。
丸め方が ROUND_HALF_EVEN と書かれた列では、先に偶数の側へ丸める。配列や STRUCT の中に制限のある列では、それを要素や欄ごとに当てはめる（`limitsFn`）。 -/
def Limit.rounded (l : Limit) (t : Ty) (e : Expr) : Expr :=
  match l.inside, l.digits with
  | some c, _ => .call (limitsFn t c) t [e]
  | none, none => e
  | none, some (p, s) =>
    writtenCall typeDigitsName t ((if l.even = some true then roundedToEven t e (s.getD 0) else e) :: typeNumber p :: (s.map typeNumber).toList) false

/-- **What the author wrote, without what the column adds.** Every value that is written to a column has gone through `Limit.rounded`, so its outermost
call is the one of the column (`before_rounded`). A CAST the author writes stays: it stands below that call.

意味: 列に書く値の式 `e` から、列の制限を当てはめる計算（`Limit.rounded`）を除いた式。それが付いていない式（列、定数の NULL など）は、そのまま。 -/
def Limit.before (l : Limit) (e : Expr) : Expr :=
  match l.inside, l.digits, e with
  | some _, _, .call f _ [a] => if f.name = columnLimitsName then a else e
  | none, some _, .call f _ (a :: _) =>
    if f.name = typeDigitsName then
      match l.even, a with
      | some true, .call _ _ (x :: _) => x
      | _, _ => a
    else e
  | _, _, _ => e

/-- Nothing but the calls of the column is taken away. -/
theorem Limit.before_rounded (l : Limit) (t : Ty) (e : Expr) : l.before (l.rounded t e) = e := by
  obtain ⟨_, _, digits, even, inside, _⟩ := l
  cases inside with
  | some c => simp [Limit.before, Limit.rounded, limitsFn]
  | none => cases digits with
    | none => simp [Limit.before, Limit.rounded]
    | some d => rcases even with _ | _ | _ <;> simp [Limit.before, Limit.rounded, writtenCall, roundedToEven]

/-- 意味: 文が変えるテーブルの、列 `c` の制限。 -/
def Target.limitOf (t : Target) (c : Col) : Limit := ((t.cols.zip t.limits).lookup c).getD {}

/-- 意味: 書かれたテーブルを、見えるテーブルと照らし合わせる。木の中の列が、テーブルのすべての列で、宣言の順に並んでいることを確かめる。 -/
def Scope.targetOf (s : Scope) (t : RawTarget) : V (Target × ScopeTable) :=
  match s.table? t.2.1 with
  | none => notCovered "statement" ("changes the table " ++ t.2.1) "the table of the pipeline, when it exists, or a table made before in the script"
  | some x =>
    if t.1.all.map (fun c => (c.name, c.type)) = x.cols ∧ t.2.2.1 = List.range x.cols.length then .ok (⟨x.name, t.1.all, x.limits⟩, x)
    else refuse (.inconsistent "ResolvedTableScanProto" ("the columns of " ++ x.name ++ " are not those that were declared"))

/-- 意味: 列に書く NULL。 -/
def nullOf (t : Ty) : Expr := .lit t .null false 0

def trueExpr : Expr := .lit (.simple "BOOL") (.bool true) false 0

/-- 意味: `values` が値を与える列にはその式を、ほかの列には `other` を置いた、新しい行の式。 -/
def newRow (t : Target) (values : List (Col × Expr)) (other : Col → Expr) : List Expr :=
  t.cols.map fun c => ((values.find? (·.1 == c)).map (·.2)).getD (other c)

/-- 意味: 列 `c` の既定の値について分かっていること。`ds` は、テーブルの列の順の、既定の値。 -/
def defaultAt (t : Target) (ds : List Default) (c : Col) : Default := ((t.cols.zip ds).lookup c).getD (.unknown "it is not known")

/-- The documentation does not say when the default value of a column with a precision is rounded: when the default is set or when it is written.
The value stored is the same: the column holds only values with `S` digits, so the value is rounded by the one mode of the column. Where it does not fit into
`P` digits, the statement that sets the default already fails (`RawStmt.checks`); the model has the error at the statement that writes it as well.

意味: 値を与えられない列に書く式。既定の値が無ければ NULL、分からなければ断る。既定の値にも、書かれた値と同じに、列の制限を当てはめる（`Limit.rounded`）。 -/
def defaultValue (t : Target) (ds : List Default) (c : Col) : V Expr :=
  match defaultAt t ds c with
  | .none => .ok (nullOf c.type)
  | .expr _ v =>
    if v.type == c.type then .ok ((t.limitOf c).rounded c.type v)
    else notCovered "the default value" ("of " ++ c.name ++ " of " ++ t.name ++ ": it has another type than the column") "a default value of the type of the column"
  | .unknown why =>
    notCovered "the default value" ("of " ++ c.name ++ " of " ++ t.name ++ ": " ++ why) "a value for this column in the statement, or a default value written as a supported expression"

/-- 意味: 列 `c` に書く値の式。DEFAULT なら、既定の値。 -/
def givenValue (t : Target) (ds : List Default) (c : Col) : RawValue → V Expr
  | .inl _ => defaultValue t ds c
  | .inr e => .ok ((t.limitOf c).rounded c.type e)

/-- 意味: INSERT が既定の値を使う列の名前。書かれていない列と、DEFAULT と書かれた列。 -/
def leftToDefault (t : Target) (cols : List Col) (rows : List (List RawValue)) : List String :=
  (((t.cols.filter fun c => !cols.contains c) ++ ((rows.flatMap fun r => cols.zip r).filter fun x => x.2.isLeft).map (·.1)).map (·.name)).eraseDups

/-- 意味: UPDATE の項目のうち、DEFAULT と書かれた列の名前。 -/
def assignedDefault (items : List (Expr × RawValue)) : List String := items.filterMap fun
  | (.col c _, .inl _) => some c.name
  | _ => none

/-- 意味: 既定の値を使う列 `cols` のうち、前提に挙げるもの。スクリプトの中で作られたテーブルでは、無い。対象のほかのテーブルでは、既定の値が無いとした列だけである。
スクリプトの文が既定の値を決めた列では、その値を書くので、挙げない。 -/
def Scope.trusted (s : Scope) (x : ScopeTable) (cols : List String) : List String :=
  if x.made then [] else if x.name = s.target then cols else cols.filter fun c => match ((x.cols.map (·.1)).zip x.defaults).lookup c with
    | some .none => true
    | _ => false

/-- 意味: 前からあるテーブルの列 `cols` の既定の値を使ったとき、それが作成の文の書いたものであることを、外で確かめることに加える。対象のほかの、宣言された
テーブルでは、既定の値が無いことを加える（`Scope.trusted`）。スクリプトの中で作られたテーブルでは、何も加えない。 -/
def Scope.relies (s : Scope) (x : ScopeTable) (cols : List String) : Scope :=
  if (s.trusted x cols).isEmpty then s
  else { s with notes := s.notes ++ [if x.name ≠ s.target then
      "No default value is set for these columns of the table " ++ x.name ++ ", to which a statement around the query gives no value: " ++ ", ".intercalate (s.trusted x cols) ++
        ". Flowtract takes it that NULL is written there; the declaration of a table does not say whether a column has a default value."
    else "If the table " ++ x.name ++ " is there before the run, the default values of its columns " ++ ", ".intercalate (s.trusted x cols) ++
      " are those that the statements creating it write, and there is none where they write none."] }

/-- 意味: 新しい行に値を与える列の並びを確かめる。同じ列が 2 度なく、どれもテーブルの列で、値の型が列の型と同じであること。書かれていない列と、
DEFAULT と書かれた列には、既定の値を置く。それが分からなければ断る。 -/
def Scope.rowOf (t : Target) (ds : List Default) (cols : List Col) (values : List RawValue) : V (List Expr) :=
  if cols.length ≠ values.length ∨ ¬ cols.Nodup ∨ !cols.all t.cols.contains ∨ !(cols.zip values).all (fun x => x.1.type == valueType x.2) then
    refuse (match values.find? (fun v => (valueType v).sql?.isNone) with
      | some v => .exprType (valueType v).show
      | none => .inconsistent "ResolvedInsertStmtProto" "the values do not fit the columns")
  else do
    let given ← mapV (fun x => (givenValue t ds x.1 x.2).map fun v => (x.1, v)) (cols.zip values)
    let rest ← mapV (fun c => (defaultValue t ds c).map fun v => (c, v)) (t.cols.filter fun c => !cols.contains c)
    .ok (newRow t (given ++ rest) fun c => nullOf c.type)

/-- 意味: UPDATE の項目を、列とその新しい値の組にする。 -/
def setsOf (t : Target) (ds : List Default) (items : List (Expr × RawValue)) : V (List (Col × Expr)) := do
  let sets ← mapV (fun x => match x.1 with
    | .col c false => if t.cols.contains c && c.type == valueType x.2 then (givenValue t ds c x.2).map fun v => (c, v) else refuse (.inconsistent "ResolvedUpdateItemProto" "not a column of the table, or a value of another type")
    | _ => notCovered "UPDATE" "sets a field of a STRUCT" "whole columns") items
  if (sets.map (·.1)).Nodup then .ok sets else refuse (.inconsistent "ResolvedUpdateItemProto" "a column is set twice")

/-- 意味: ソースの行に、変数の値を 1 つずつ、別の射影で足したもの。変数のテーブルはちょうど 1 行を持つので、ソースの行は変わらない。`k` は、変数の数。列の番号に `k` を足したものを、
サブクエリの列に使う。 -/
def sourceWith (k : Nat) (source : Scan) : List (Col × String) → Scan
  | [] => source
  | (c, n) :: rest =>
    sourceWith k (.project ⟨source.head.all ++ [c], false, []⟩ [(c, .subquery c.type "SCALAR" [] none (.table ⟨[{ c with id := c.id + k }], false, []⟩ n "" [0]))] source) rest

/-- 意味: MERGE の句を、規則の結果から作る。 -/
def Scope.clauseOf (t : Target) (ds : List Default) (c : RawClause) : V Clause := do
  let (side, cond, action, cols, row, items) := c
  let side ← match side with
    | "MATCHED" => .ok Side.both
    | "NOT_MATCHED_BY_SOURCE" => .ok Side.target
    | "NOT_MATCHED_BY_TARGET" => .ok Side.source
    | x => refuse (.value "ResolvedMergeWhenProto" "match_type" x "MATCHED, NOT_MATCHED_BY_SOURCE and NOT_MATCHED_BY_TARGET")
  let cond := cond.getD trueExpr
  match action, cols, row, items, side with
  | "DELETE", [], none, [], .both | "DELETE", [], none, [], .target => .ok ⟨side, cond, none⟩
  | "UPDATE", [], none, items, .both | "UPDATE", [], none, items, .target => do
    let sets ← setsOf t ds items
    .ok ⟨side, cond, some (newRow t sets fun c => .col c false)⟩
  | "INSERT", cols, some row, [], .source => do .ok ⟨side, cond, some (← Scope.rowOf t ds cols row)⟩
  | a, _, _, _, _ => refuse (.inconsistent "ResolvedMergeWhenProto" ("the action " ++ a ++ " does not fit the clause"))

/-- 意味: 新しいテーブルに書かれていてもよい設定。行と列に関わらない設定と、パーティションの絞り込みの要求。要求は、後のクエリについての前提として述べる
（`demandsFilter`）。 -/
def harmlessOptions : List String := describingOptions ++ ["require_partition_filter"]

/-- 意味: `TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL n HOUR)`（か `DAY`）を解析した式で、`n` が 1 以上で、足した時刻がどの実行でも TIMESTAMP の範囲に
入ること（`expiryFits`）。日付の部分の番号は、DAY が 3、HOUR が 7。 -/
def hoursFromNow (e : Msg) : Bool :=
  match call? e with
  | some ("GoogleSQL:timestamp_add", [now, n, part]) =>
    (match call? now with | some ("GoogleSQL:current_timestamp", []) => true | _ => false) &&
    (match literal? n >>= (·.get? "int64_value"), literal? part >>= (·.get? "enum_value") with
      | some [.int i], some [.int 7] => expiryFits (i.toNat * 3600) == some true
      | some [.int i], some [.int 3] => expiryFits (i.toNat * 86400) == some true
      | _, _ => false)
  | _ => false
where
  call? (m : Msg) : Option (String × List Msg) := do
    let c ← oneMsg (← oneMsg (← oneMsg m "resolved_function_call_base_node") "resolved_function_call_node") "parent"
    match (← oneMsg c "function").get? "name" with
    | some [.str n] => some (n, ((c.get? "argument_list").getD []).filterMap fun | .msg x => some x | _ => none)
    | _ => none
  literal? (m : Msg) : Option Msg := do oneMsg (← oneMsg (← oneMsg m "resolved_literal_node") "value") "value"

/-- 意味: 解析した式が、NULL の定数であること。 -/
def constantNull (m : Msg) : Bool := match hoursFromNow.literal? m with | some (.mk _ []) => true | _ => false

/-- 意味: 新しいテーブルの設定が、パーティションの列で絞らない問い合わせを断るようにすること。値が FALSE と書かれているときだけ、そうでない。 -/
def demandsFilter (os : List RawOption) : Bool :=
  os.any fun (_, n, v, _) => n == "require_partition_filter" && (hoursFromNow.literal? v.msg >>= (·.get? "bool_value")) != some [.bool false]

/-- 意味: 設定 `os` に、パーティションの列での絞り込みを求めるかどうかが書かれていれば、その値。無ければ「なし」。 -/
def filterWritten (os : List RawOption) : Option Bool :=
  if os.any (·.2.1 == "require_partition_filter") then some (demandsFilter os) else none

/-- Whether a value is written as a constant. -/
def Kept.isConstant (k : Kept) : Bool := (oneMsg k.msg "resolved_literal_node").isSome

/-- 意味: ARRAY の値の要素が、どれも、2 つの文字列からなる STRUCT で、BigQuery が許すラベルのキーと値で、同じキーが 2 度無いこと。 -/
def labelValues (vs : List Val) : Bool :=
  decide (vs.length ≤ 64) && decide (vs.map fun
    | .msg (.mk _ [("struct_value", [.msg (.mk _ [("field", k :: _)])])]) => k
    | v => v).Nodup && vs.all fun
    | .msg (.mk _ [("struct_value", [.msg (.mk _ [("field", [.msg (.mk _ [("string_value", [.str k])]), .msg (.mk _ [("string_value", [.str v])])])])])]) => labelText true k && labelText false v
    | _ => false

/-- The analyzer does not compare the value of an option with the type the option takes; BigQuery does, and refuses the statement at every run.

意味: 定数で書いた値 `v` が、設定 `n` の受け付ける種類の値であること。NULL は、どの設定でもよい。種類を決めていない設定では、どの値でもよいとする。 -/
def constantFits (n : String) (v : Msg) : Bool :=
  match hoursFromNow.literal? v with
  | some (.mk _ []) => true
  | some (.mk _ [(k, [x])]) =>
    if ["description", "friendly_name"].contains n then k == "string_value"
    else if ["enable_change_history", "require_partition_filter"].contains n then k == "bool_value"
    else if n == "labels" then k == "array_value" && match x with
      | .msg (.mk _ []) => true
      | .msg (.mk _ [("element", vs)]) => labelValues vs
      | _ => false
    else if n == "partition_expiration_days" then match x with
      | .int i => k == "int64_value" && decide (0 < i)
      | .double b => k == "double_value" && decide (0 < Float.ofBits b)
      | _ => false
    else true
  | _ => false

/-- 意味: 解析した式の型。式の種類によらず、入れ子の先頭にある `type` を読む。 -/
def writtenType? : Nat → Msg → Option Ty
  | 0, _ => none
  | n + 1, m => match m.get? "type", m.get? "parent", m.fields with
    | some [.msg t], _, _ => (ty.parse t).toOption
    | _, some [.msg p], _ => writtenType? n p
    | _, _, [(_, [.msg x])] => writtenType? n x
    | _, _, _ => none

mutual
/-- 意味: 式の中に、問い合わせが書かれていること。 -/
def asks : Msg → Bool
  | .mk _ fs => asksF fs
def asksF : List (String × List Val) → Bool
  | [] => false
  | (f, vs) :: rest => f == "resolved_subquery_expr_node" || asksV vs || asksF rest
def asksV : List Val → Bool
  | [] => false
  | .msg m :: vs => asks m || asksV vs
  | _ :: vs => asksV vs
end

/-- BigQuery computes such a value when the statement runs (observed 2026-12-26 for `description = CONCAT('a', 'b')`); it refuses labels with a computed text. That it ends without
an error is part of the premise that every passed-over text has (`passedNote`).

意味: 式 `v` の値が、説明の設定 `n` の受け付ける型で、式に問い合わせが書かれていないこと。 -/
def computedFits (n : String) (v : Kept) : Bool :=
  !asks v.msg &&
  match writtenType? 16 v.msg with
  | some (.simple "STRING") => ["description", "friendly_name"].contains n
  | _ => false

/-- 意味: 設定 `n` に書かれた値を断る理由。受け付ける型の式（`computedFits`）でも定数でもないものと、設定が受け付ける種類の値でないもの。 -/
def valueReason (n : String) (v : Kept) (column : Bool := false) : Option ReadRefusal :=
  if !v.isConstant then if computedFits n v then none else some (.value "ResolvedOptionProto" "value" ("an expression for " ++ n) "a constant, or for description and friendly_name a text that is computed without a query")
  else if constantFits n v.msg then
    if n == "description" && (match hoursFromNow.literal? v.msg >>= (·.get? "string_value") with | some [.str s] => descriptionTooLong column s | _ => false) then
      some (.value "ResolvedOptionProto" "value" "a description longer than BigQuery allows" "at most 16,384 characters for a table and 1,024 for a column")
    else none
  else some (.value "ResolvedOptionProto" "value" ("a value that " ++ n ++ " does not take, so that BigQuery refuses the statement")
    ("NULL, or: a text (description, friendly_name), TRUE or FALSE (enable_change_history, require_partition_filter), a number greater than 0 (partition_expiration_days), a list of pairs of texts, no key twice (labels: " ++ labelRule ++ ")"))

/-- 意味: 設定に定数で書かれた丸め方が、ROUND_HALF_EVEN かどうか。公式文書が挙げる 2 つのどちらでもなければ「なし」。 -/
def roundingWritten (value : Msg) : Option Bool :=
  match hoursFromNow.literal? value >>= (·.get? "string_value") with
  | some [.str "ROUND_HALF_EVEN"] => some true
  | some [.str "ROUND_HALF_AWAY_FROM_ZERO"] => some false
  | _ => none

/-- 意味: 設定 `os` の、名前が `name` のものに書かれた丸め方。無ければ「なし」。 -/
def roundingOf (name : String) (os : List RawOption) : Option Bool :=
  os.findSome? fun (_, n, v, _) => if n == name then roundingWritten v.msg else none

/-- Which rows go is not read from the value: the model lets every row go.

意味: 分割の期限の設定であること。 -/
def expiresPartitions (o : RawOption) : Bool := o.2.1 == "partition_expiration_days"

/-- 意味: 新しいテーブルの設定を断る理由。式で書いた値は、説明と札のほかでは断る（期限の `hoursFromNow` を除く）。 -/
def optionReasons (os : List RawOption) : List ReadRefusal :=
  os.filterMap fun (q, n, v, x) =>
    if (n == "default_rounding_mode" && (roundingWritten v.msg).isSome) || (n == "expiration_timestamp" && (hoursFromNow v.msg || constantNull v.msg)) then none
    else if harmlessOptions.contains n || expiresPartitions (q, n, v, x) then valueReason n v
    else some (.value "ResolvedOptionProto" "name" n
      (acceptedInstead (harmlessOptions ++ ["default_rounding_mode", "partition_expiration_days", "expiration_timestamp as a number of hours from now"]) n))

/-- 意味: 文が、テーブル `name` に分割の期限を設定した後に見えるもの。 -/
def Scope.fades (s : Scope) (name : String) (os : List RawOption) : Scope :=
  if os.any expiresPartitions then { s with fading := s.fading ++ [name] } else s

/-- 意味: 期限の付いた新しいテーブルについて、外部で確認する前提の文。期限までの時間は、文が書いたもの（`hoursFromNow` が読むもの。日で書かれていれば、24 倍した時間）。 -/
def expiryNotes (c : RawTable) : List String :=
  c.1.2.1.filterMap fun (_, n, v, _) =>
    if n != "expiration_timestamp" || constantNull v.msg then none else
      let hours := match hoursFromNow.call? v.msg with
        | some (_, [_, k, unit]) => (match hoursFromNow.literal? k >>= (·.get? "int64_value") with | some [.int h] => toString (match hoursFromNow.literal? unit >>= (·.get? "enum_value") with | some [.int 3] => 24 * h | _ => h) | _ => "some")
        | _ => "some"
      some ("The table " ++ pathName c.1.1.2.1 ++ " is created with an expiry of " ++ hours ++
        " hours after its creation. Confirm outside that the script ends before that time: every later statement, and every reader of the table, finds the table still there.")

/-! ### What a statement says, in one line

A premise about a statement names it by what it says, so that a reader finds it in the SQL. Every part is written, or it is counted as left out (`unsaid`): a long one,
an expression, a value of a kind that `shownValue` does not know. `shortly` then names the place of the statement. -/

/-- 意味: 文が言うことのうち、式や型のように、書かないもの。書かないことが `shortly` に見えるように、`all` なら印を付ける。 -/
def unsaid (all : Bool) : String := if all then "… (left out)" else "…"

/-- 意味: FLOAT64 の値を、小数点の後 6 桁までの 10 進の数で書いたもの。それで正確に書けなければ「なし」。 -/
def decimalText (bits : UInt64) : Option String :=
  let x := Float.ofBits bits
  let k := (x * 1000000).round.toInt64.toInt
  if x.abs < 1000000000 && Float.ofInt k / 1000000 == x then
    let digits := (toString (1000000 + k.natAbs % 1000000)).toList.drop 1
    let part := (digits.reverse.dropWhile (· == '0')).reverse
    some ((if k < 0 then "-" else "") ++ toString (k.natAbs / 1000000) ++ if part.isEmpty then "" else "." ++ String.ofList part)
  else none

mutual
/-- **What is not known here is "none", never nothing**: whoever writes the value then counts it as left out.

意味: 定数の値（`ValueProto`）を書いたもの。文字列は引用符で囲む。知らない種類の値では「なし」。 -/
def shownValue (all : Bool) : Msg → Option String
  | .mk _ [] => some "NULL"
  | .mk _ [(n, [v])] => match v with
    | .str s => if n == "string_value" then some (shownString all s) else none
    | .int i => if n == "int64_value" then some (toString i) else none
    | .bool b => if n == "bool_value" then some (toString b) else none
    | .double b => if n == "double_value" then decimalText b else none
    | .msg (.mk _ []) => if n == "array_value" then some "[]" else none
    | .msg (.mk _ [(k, vs)]) =>
      if n == "array_value" && k == "element" then (shownValues all vs).map fun xs => "[" ++ briefly all xs ++ "]"
      else if n == "struct_value" && k == "field" then (shownValues all vs).map fun xs => "(" ++ briefly all xs ++ ")"
      else none
    | _ => none
  | _ => none
/-- 意味: 値の並びを、1 つずつ `shownValue` で書いたもの。書けないものがあれば「なし」。 -/
def shownValues (all : Bool) : List Val → Option (List String)
  | [] => some []
  | .msg m :: vs => (shownValue all m).bind fun t => (shownValues all vs).map (t :: ·)
  | _ :: _ => none
end

/-- 意味: 式 `k` を書いたもの。`shownValue` の書ける定数でなければ、書かないことの印。 -/
def keptText (all : Bool) (k : Kept) : String := ((hoursFromNow.literal? k.msg).bind (shownValue all)).getD (unsaid all)

/-- 意味: 式 `k` が、NULL の定数であること。 -/
def Kept.isNull (k : Kept) : Bool := constantNull k.msg

/-- 題名: 文が言うことを書いた文は、何も省いていないか、省いたことと、分かっている文の場所とを挙げている

変数:
* `place` — 文の場所。例: `line 3, column 1 of SQL text 1 the artifact gives to run before the query`
* `text` — 文が言うこと。真なら全部、偽なら短く書いたもの -/
theorem shortly_whole (place : Option String) (text : Bool → String) :
    shortly place text = text true ∨ shortly place text = text false ++ shortenedAt place := by
  unfold shortly
  split
  · rename_i h; exact .inl h.symm
  · exact .inr rfl

/-- 意味: 設定 1 つを、名前と値で書いたもの。 -/
def optionText (all : Bool) (o : RawOption) : String := o.2.1 ++ " = " ++ keptText all o.2.2.1

/-- 意味: 設定 `os` を `OPTIONS` として書いたもの。 -/
def optionsText (all : Bool) (os : List RawOption) : String := "OPTIONS (" ++ briefly all (os.map (optionText all)) ++ ")"

/-- 意味: 設定 `os` が、変更の履歴を残すと決めるとき、それについての前提の文。 -/
def historyNotes (name : String) (os : List RawOption) : List String :=
  if os.any fun o => o.2.1 == "enable_change_history" && keptText true o.2.2.1 == "true" then [historyNote name] else []

/-- 意味: 型が `t` の列の中の、欄に付いた設定。場所とともに並べる。 -/
def innerOptions : Nat → String → Ty → List Kept → List (String × List RawOption)
  | 0, _, _, _ => []
  | n + 1, path, t, ks =>
    let one (x : (String × Ty) × Kept) : List (String × List RawOption) := match noteRule.parse x.2.msg with
      | .ok (_, os, inner, _) => (x.1.1, os) :: innerOptions n x.1.1 x.1.2 inner
      | .error _ => []
    match t with
    | .array u => ([(path ++ "[]", u)].zip ks).flatMap one
    | .struct fs => ((fs.map fun f => (path ++ "." ++ f.1, f.2)).zip ks).flatMap one
    | _ => []

/-- 意味: 新しいテーブルかその列に、説明や札（`describingOptions`）が付いているとき、それについて外部で確認する前提の文。前からあるかもしれないテーブルが変更の履歴を
残すなら、その前提も加える。 -/
def describedNotes (place : Option String) (c : RawTable) : List String :=
  let describes (os : List RawOption) := os.filter fun o => describingOptions.contains o.2.1
  let columns (all : Bool) := c.1.2.2.1.filterMap fun d =>
    let os := describes ((d.2.2.1.map (·.2.1)).getD [])
    let inner := (innerOptions shapeDepth (clipped all 120 d.1) d.2.1 ((d.2.2.1.map (·.2.2.1)).getD [])).filterMap fun x =>
      if (describes x.2).isEmpty then none else some (clipped all 120 x.1 ++ " " ++ optionsText all (describes x.2))
    let texts := (if os.isEmpty then [] else [clipped all 120 d.1 ++ " " ++ optionsText all os]) ++ inner
    if texts.isEmpty then none else some (", ".intercalate texts)
  let table := describes c.1.2.1
  let said (all : Bool) := (if table.isEmpty then [] else [optionsText all table]) ++ columns all
  (if (said false).isEmpty then [] else [passedNote (shortly place fun all => "CREATE TABLE with " ++ briefly all (said all)) (pathName c.1.1.2.1) optionEffect]) ++
    if c.1.1.2.2.2 == "CREATE_OR_REPLACE" || c.1.1.2.2.1 == "CREATE_TEMP" then [] else historyNotes (pathName c.1.1.2.1) c.1.2.1

/-- 意味: 列に付ける設定を断る理由。受け付けるのは、定数で書いた `columnOptions` だけ。 -/
def columnOptionReasons (os : List RawOption) : List ReadRefusal :=
  os.filterMap fun (_, n, v, _) =>
    if !columnOptions.contains n then some (.value "ResolvedOptionProto" "name" (n ++ " of a column")
      (if describingOptions.contains n then ", ".intercalate columnOptions ++ " (" ++ n ++ " is no option of a column)" else acceptedInstead columnOptions n))
    else valueReason n v true

/-- 意味: 列か欄の設定を断る理由。`rounds` は、型が NUMERIC か BIGNUMERIC で、丸め方を書けること。 -/
def roundableReasons (rounds : Bool) (os : List RawOption) : List ReadRefusal :=
  columnOptionReasons (os.filter fun (_, n, v, _) => !(n == "rounding_mode" && (roundingWritten v.msg).isSome && rounds))

/-- **The limits inside a column.** The page of CREATE TABLE writes a length, a precision and NOT NULL at the elements of an ARRAY and at the fields of a
STRUCT, and `rounding_mode` at a field; the default rounding mode of a table is that of its columns and of the fields of a STRUCT. That it is also that
of the elements of an ARRAY is not written there; it was observed, a finite number of times (`TrustBoundary`).

意味: 型が `t` の列か、要素か、欄の中の制限を、値への変換にしたもの。右は、桁数の指定があり、丸め方がどこにも書かれていない所。`table` は、テーブルに書かれた
既定の丸め方、`elem` は配列の要素であること、`path` は列の中での場所。`note` のうち、NOT NULL は、外側が見る。制限が無ければ `keep`。 -/
def insideLimit (table : Option Bool) : Nat → Bool → String → Core.SqlType → RawNote → V (Core.Conv × List String)
  | 0, _, _, _, _ => refuse (.inconsistent "ResolvedColumnAnnotationsProto" "a type nested too deeply")
  | k + 1, elem, path, t, (_, os, ks, p) => do
    withReasons (if elem && !os.isEmpty then [.value "ResolvedColumnAnnotationsProto" "option_list" ("options of the elements of an array, at " ++ path) "options of columns and fields"]
      else roundableReasons (t == .numeric || t == .bignumeric) os) (.ok ())
    let text (l : Core.TypeLimit) (n : Int) : V (Core.Conv × List String) :=
      if 1 ≤ n then .ok (.limited l false n.toNat 0, []) else refuse (.inconsistent "StringTypeParametersProto" "a length below 1")
    let digits (big : Bool) (n : Int) (s : Option Int) : V (Core.Conv × List String) :=
      let mode := (roundingOf "rounding_mode" os).or table
      if n < 1 || s.getD 0 < 0 then refuse (.inconsistent "NumericTypeParametersProto" "a precision below 1 or a scale below 0")
      else .ok (.limited (.digits big) (mode == some true) n.toNat (s.getD 0).toNat, if mode.isNone then [path] else [])
    match t, p.getD (none, none), ks with
    | _, (none, none), [] => .ok (.keep, [])
    | .string, (some n, none), [] => text .chars n
    | .bytes, (some n, none), [] => text .octets n
    | .numeric, (none, some (n, s)), [] => digits false n s
    | .bignumeric, (none, some (n, s)), [] => digits true n s
    | .array u, (none, none), [c] => do
      let note ← noteRule.parse c.msg
      let x ← insideLimit table k true (path ++ "[]") u note
      .ok (if note.1.getD false then .full x.1 else if x.1 = .keep then .keep else .elems x.1, x.2)
    | .struct fs, (none, none), ks =>
      if fs.length < ks.length then refuse (.inconsistent "ResolvedColumnAnnotationsProto" "more children than fields")
      else do
        let xs ← mapV (fun (f : (String × Core.SqlType) × Nat) => do
          let note : RawNote ← match ks[f.2]? with
            | some c => noteRule.parse c.msg
            | none => .ok (none, [], [], none)
          let x ← insideLimit table k false (path ++ "." ++ f.1.1) f.1.2 note
          .ok (f.1.1, note.1.getD false, x)) fs.zipIdx
        .ok (if xs.all fun x => !x.2.1 && decide (x.2.2.1 = .keep) then .keep
          else .struct (xs.foldr (fun x rest => if x.2.1 then .needed x.1 x.2.2.1 rest else .field x.1 x.2.2.1 rest) .empty), xs.flatMap (·.2.2.2))
    | t, _, _ => notCovered "CREATE TABLE" ("a length, a precision or a part at " ++ path ++ ", which has the type " ++ t.text) "a length of STRING and BYTES, a precision of NUMERIC and BIGNUMERIC"

/-- 意味: 新しい列の制限。`table` は、テーブルに書かれた既定の丸め方。列に書かれた丸め方が、それに優先する。配列や STRUCT の中の制限は、`insideLimit` が読む。 -/
def columnLimit (table : Option Bool) (c : RawColumn) : V Limit :=
  match c.2.2.1 with
  | none => .ok {}
  | some (required, options, inner, parameters) =>
    if !inner.isEmpty then
      match c.2.1.sql? with
      | none => notCovered "CREATE TABLE" ("a column of type " ++ c.2.1.show ++ " with a limit inside") "a type with a meaning"
      | some t => do
        let x ← insideLimit table shapeDepth false "" t (none, [], inner, parameters)
        if x.1 = .keep then .ok { required := required.getD false }
        -- what the call will mean is looked up here, so that a limit that would not come back as it was written is refused
        else if x.1.to t = some t ∧ typedOf (limitsFn c.2.1 x.1) = some (.lib (.nested (.convert x.1))) then
          .ok { required := required.getD false, inside := some x.1, unsaid := x.2 }
        else refuse (.inconsistent "ResolvedColumnAnnotationsProto" "limits that do not fit the type of the column")
    else match c.2.1, parameters.getD (none, none) with
    | _, (none, none) => .ok { required := required.getD false }
    | .simple "STRING", (some n, none) | .simple "BYTES", (some n, none) =>
      if 1 ≤ n then .ok { required := required.getD false, length := some n.toNat } else refuse (.inconsistent "StringTypeParametersProto" "a length below 1")
    | .simple "NUMERIC", (none, some d) | .simple "BIGNUMERIC", (none, some d) =>
      .ok { required := required.getD false, digits := some d, even := (roundingOf "rounding_mode" options).or table }
    | t, _ => notCovered "CREATE TABLE" ("a column of type " ++ t.show ++ " with a length or a precision") "a length of STRING and BYTES, a precision of NUMERIC and BIGNUMERIC"

/-- The analyzer puts a cast to the type of the column with its length or precision, `CAST(x AS NUMERIC(5, 2))` for example, around every default value of CREATE TABLE, also
around one that is written as such a cast. BigQuery applies the limit of the column, with its rounding mode, to the value that is written (observed 2026-12-26), as it does for
every other value, so that cast is taken off.

意味: 列の制限 `l` と同じ長さか桁数を当てはめる呼び出しなら、当てはめる前の式。ほかの式は、そのまま。 -/
def Expr.asWritten (l : Limit) (e : Expr) : Expr :=
  match e, l.digits, l.length with
  | .call f _ [a, .lit _ (.int p) _ _, .lit _ (.int s) _ _], some d, _ => if f.name = typeDigitsName ∧ p = d.1 ∧ s = d.2.getD 0 then a else e
  | .call f _ [a, .lit _ (.int p) _ _], some d, _ => if f.name = typeDigitsName ∧ p = d.1 ∧ d.2.getD 0 = 0 then a else e
  | .call f _ [a, .lit _ (.int n) _ _], none, some m => if f.name = typeLengthName ∧ n = m then a else e
  | _, _, _ => e

/-- 意味: CREATE TABLE の列の、既定の値。解析器が加えた、列の長さか桁数への変換を取り除く（`Expr.asWritten`）。 -/
def RawColumn.initial (d : RawColumn) : Default :=
  match ((d.2.2.2.2.2.map (·.2)) : Option Default) with
  | none => .none
  | some (.expr k e) => .expr k (e.asWritten ((columnLimit none d).toOption.getD {}))
  | some x => x

/-- 意味: ALTER がテーブルかビューに付ける設定を断る理由。`table` は、設定がテーブルに付くこと。ビューに付くなら「いいえ」。 -/
def alterReasons (table : Bool) (os : List RawOption) : List ReadRefusal :=
  os.filterMap fun (_, n, v, _) =>
    if !describingOptions.contains n then some (.value "ResolvedOptionProto" "name" n (acceptedInstead describingOptions n))
    else if !table && ofTablesOnly n then some (.value "ResolvedOptionProto" "name" (n ++ ", which is an option of tables only") (", ".intercalate (describingOptions.filter (!ofTablesOnly ·))))
    else valueReason n v

/-- BigQuery refuses NOT NULL for a column and for a field of type ARRAY, and accepts `ARRAY<INT64 NOT NULL>` (observed 2026-12-26). The analyzer accepts all of them.
The depth is that of `insideLimit`, which refuses what is deeper.

意味: 型が `t` の列か、要素か、欄に付いた印のどこかで、ARRAY の列か欄に NOT NULL が付いていること。 -/
def requiredArray : Nat → Ty → RawNote → Bool
  | 0, _, _ => false
  | k + 1, t, (required, _, children, _) =>
    let below (x : Ty × Kept) : Bool := match noteRule.parse x.2.msg with
      | .ok n => requiredArray k x.1 n
      | .error _ => false
    match t with
    | .array u => required.getD false || (children.map fun c => (u, c)).any below
    | .struct fs => ((fs.map (·.2)).zip children).any below
    | _ => false

/-- 意味: 新しい列の設定と印を断る理由。丸め方は、NUMERIC と BIGNUMERIC の列にだけ書ける。NOT NULL は、ARRAY の列と欄には書けない。 -/
def columnReasons (d : RawColumn) : List ReadRefusal :=
  (if d.2.2.1.any (requiredArray shapeDepth d.2.1) then [.value "script" "NOT NULL" ("NOT NULL on an array, in the column " ++ d.1 ++ ", which BigQuery refuses") "no NOT NULL there; an array of a table is never NULL"] else []) ++
  roundableReasons ([Ty.simple "NUMERIC", .simple "BIGNUMERIC"].contains d.2.1) ((d.2.2.1.map (·.2.1)).getD [])

/-- 意味: LIKE の元のテーブルの名前。LIKE が無ければ「なし」。 -/
def likeName : Option RawLike → V (Option String)
  | none => .ok none
  | some (none, 0, none) => .ok none
  | some (some a, i, some b) => if a = b ∧ i = 0 then .ok (some a) else refuse (.inconsistent "TableRefProto" "two names, or a number of its own")
  | some _ => refuse (.inconsistent "TableRefProto" "a table without a name")

/-- 意味: パーティションの条件を求めるテーブルを作るとき、外で確かめること。 -/
def filterNote (name : String) : String := "CREATE TABLE " ++ name ++
  " demands a partition filter. Every query that reads this table has a condition that refers to the partitioning column only; a query without one fails."

/-- 意味: `openInputNote` の、テーブルの一覧の前の文。 -/
def openInputStart : String :=
  "This node reads or changes these tables, which the pipeline does not make, directly or through a view, at a place where Flowtract does not recognise a condition that satisfies a demand for a partition filter: ["

/-- 意味: `openInputNote` の、テーブルの一覧の後の文。 -/
def openInputEnding : String :=
  "]. Confirm outside that none of them demands one (require_partition_filter), or that each such place has the condition on the partitioning column: BigQuery refuses a statement without it. If this node is a view, the places are the queries that read it."

/-- 意味: `columnInputNote` の、テーブルの一覧の前の文。 -/
def columnInputStart : String :=
  "This node reads or changes these tables, which the pipeline does not make, under a condition on the column named after each, and their declarations do not say how they are partitioned: ["

/-- 意味: `columnInputNote` の、テーブルの一覧の後の文。 -/
def columnInputEnding : String :=
  "]. Confirm outside that each of them that demands a partition filter (require_partition_filter) is partitioned by the column named, or by one of them where there are several: BigQuery refuses a statement whose conditions are on other columns only."

/-- 意味: テーブル `t` と、それを絞っている列 `cs` を並べた、`columnInputNote` の一覧の 1 項目。 -/
def columnInput (t : String) (cs : List String) : String := t ++ " (" ++ " or ".intercalate cs ++ ")"

/-- A business condition on another date than the partitioning one, `cancelled_on IS NULL`, looks like a filter where the declaration does not name the partitioning column. So the column is named, and not taken silently.

意味: 宣言から分割の列が分からない入力テーブルを、日付か時刻の列で絞ってだけ読むか変えるとき、外で確かめること。`ts` は、テーブルとその列（`columnInput`）の一覧。 -/
def columnInputNote (ts : List String) : String := columnInputStart ++ ", ".intercalate ts ++ columnInputEnding

/-- The declaration of an input table cannot say that the table demands a partition filter.

意味: パイプラインの作らないテーブル `ts` を読むか変えるところに、絞り込みの要求を満たすと分かる条件が無いとき、外で確かめること。 -/
def openInputNote (ts : List String) : String := openInputStart ++ ", ".intercalate ts ++ openInputEnding

/-- A translation states its premises as texts, so the kind is read from the text: the fixed parts before and after the list of the tables
(`isOpenInput_iff`: every text of this form is recognised, and no other).

意味: 文についての前提の文 `t` が、入力テーブルが絞り込みを要求しないことについてのもの（`openInputNote`）であること。 -/
def isOpenInput (t : String) : Bool :=
  openInputStart.toList.isPrefixOf t.toList && openInputEnding.toList.isSuffixOf (t.toList.drop openInputStart.toList.length)

theorem isOpenInput_iff (t : String) : isOpenInput t = true ↔ ∃ ts, t = openInputNote ts := by
  simp only [isOpenInput, Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix]
  constructor
  · rintro ⟨⟨r, hr⟩, h⟩
    rw [← hr, List.drop_left] at h
    obtain ⟨m, rfl⟩ := h
    refine ⟨[String.ofList m], String.toList_inj.1 ?_⟩
    simp only [openInputNote, String.toList_append, String.intercalate_singleton, String.toList_ofList, ← hr, List.append_assoc]
  · rintro ⟨ts, rfl⟩
    simp only [openInputNote, String.toList_append, List.append_assoc, List.drop_left]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- 意味: 文が書きもする、宣言されたテーブル `source` を、LIKE、COPY、CLONE の元にするとき、外で確かめること。列と制限は `ScopeTable.thereNotes` が挙げる。`filter` は、パーティションの条件の要求も引き継ぐこと。 -/
def thereTakenNote (source : String) (filter : Bool) : String :=
  "A script makes a table from " ++ source ++ " with LIKE, COPY or CLONE, and also writes " ++ source ++ ". The new table takes over its settings. Confirm outside that it has no expiration" ++
    if filter then " and demands no partition filter." else "."

/-- 意味: 新しいテーブルの設定に、期限があること。 -/
def setsExpiry (os : List RawOption) : Bool := os.any fun o => o.2.1 == "expiration_timestamp" && !constantNull o.2.2.1.msg

/-- Every field is named, so that a new one does not compile before it is decided here.

意味: 作った直後のテーブル `t`（列は書かれたものか元のもの、設定は元のもの）に、文に書かれた設定 `os` と、分割とクラスタ化 `form`（どの実行でも同じかの印とともに）を合わせたもの。書かれた既定の丸め方は、元のものに
優先する。列の制限は、丸め方を含めて変わらない。 -/
def ScopeTable.optioned : ScopeTable → List RawOption → SplitForm × Bool → ScopeTable
  | ⟨name, cols, limits, made, defaults, even, filtered, expires, _, _, drawn⟩, os, form =>
    ⟨name, cols, limits, made, defaults, (roundingOf "default_rounding_mode" os).or even, (filterWritten os).or filtered, expires || setsExpiry os, form.1, form.2, drawn⟩

/-- The page of LIKE, and those of COPY and CLONE, let the new table take over the options of the source.

意味: LIKE、COPY、CLONE で作るテーブル `name` について分かっていること。`cols` は、答えにある元の列。元のテーブルがスクリプトから見えるなら、
その制限、既定の値、パーティションの条件を求める設定、テーブルの期限と、分割の期限を引き継ぐ。見えないなら、どれも無いものとして読み、元の名前と、文が既定の丸め方を書くかどうかを、`assumed` に残す。
`os` は、文に書かれた設定で、元の設定に優先する（`ScopeTable.optioned`）。いまある列の丸め方は、欄と要素のものも、変えない。LIKE と COPY の公式文書は、
文の設定が ALTER TABLE SET OPTIONS と同じに働くと述べ、その設定の説明は、いまある列に及ばないと述べる。CLONE の文書は述べないので、BigQuery での観察による（LIKE、COPY、CLONE のどれでも、列、欄、要素の丸め方は、元のままだった）。
丸め方がどこにも書かれていない列については、元のテーブルを作る文か、前からある元のテーブルについての前提が、外で確かめることを挙げている。
パイプラインのノードが作るテーブルなら、すべてのノードを読んだ後にそれを確かめ、外のテーブルなら、外で確かめる前提とする（`Translate.takenFault?`、`Translate.takenPremises`）。 -/
def Scope.inherited (s : Scope) (what name source : String) (cols : List (String × Ty)) (os : List RawOption) : V (ScopeTable × Scope) :=
  let mode := roundingOf "default_rounding_mode" os
  let heir := if (filterWritten os).isNone then some name else none
  if source == name then notCovered what ("the table " ++ name ++ " itself") "another table"
  else match s.table? source with
    | some t =>
      if t.cols = cols then
        let s := s.relies t (t.cols.map (·.1))
        .ok ({ t with name := name, made := true },
          { s with
            copied := s.copied ++ [source]
            -- a source that took the demand for a partition filter over itself hands it on
            assumed := s.assumed ++ (if t.filtered.isNone && heir.isSome then t.laid.2.toList else []).map fun first => (first, (true, heir), [])
            fading := s.fading ++ if s.fading.contains source then [name] else []
            notes := s.notes ++ (if t.made || source == s.target then [] else [thereTakenNote source heir.isSome]) ++ (if mode.isSome then [] else roundingNotes name ((t.cols.map (·.1)).zip t.limits)) ++ (if (filterWritten os).or t.filtered == some true && !demandsFilter os then [filterNote name] else []) ++ if t.expires then [
              what ++ " " ++ source ++ " makes the table " ++ name ++ ", which takes over the expiry of " ++ source ++
                ". Confirm outside that the script ends before that time: every later statement finds the table still there."] else [] })
      else refuse (.inconsistent "ResolvedCreateTableStmtProto" ("the columns of " ++ source ++ " are not those that were declared"))
    | none =>
      if source == s.target || (s.dropped ++ s.ended).contains source then notCovered what ("the table " ++ source ++ ", which does not exist here") "a table that exists"
      else if source.toList.contains '*' then notCovered what ("the wildcard table " ++ source) "one table"
      else .ok (⟨name, cols, cols.map fun _ => {}, true, cols.map fun _ => .none, none, none, false, (([], []), some source), true, none⟩, { s with
        copied := s.copied ++ [source]
        assumed := s.assumed ++ [(source, (mode.isSome, heir), [])] })

mutual
/-- 意味: 式から、列に付いた番号と、その列のテーブルの名前を除いたもの。同じ列でも、文ごとに違う番号が付く。 -/
def unnumbered : Msg → Msg
  | .mk t fs => .mk t (unnumberedF fs)
def unnumberedF : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest => if f = "column_id" || f = "table_name" then unnumberedF rest else (f, unnumberedV vs) :: unnumberedF rest
def unnumberedV : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (unnumbered m) :: unnumberedV vs
  | v :: vs => v :: unnumberedV vs
end

/-- 意味: CREATE TABLE の文に書かれた、分割の式とクラスタ化の列。 -/
def splitOf (c : RawTable) : List Kept × List Kept := (c.2.2.1.map fun k => ⟨unnumbered k.msg⟩, c.2.2.2.1.map fun k => ⟨unnumbered k.msg⟩)

/-- BigQuery accepts a variable in the bounds of `RANGE_BUCKET` (observed 2026-12-26), and another value makes another partitioning. A variable is read by a
subquery here (`Scope.withoutConstants`).

意味: CREATE TABLE の文に書かれた分割とクラスタ化が、変数も現在の時刻も使わず、どの実行でも同じであること。 -/
def RawTable.steady (c : RawTable) : Bool := (c.2.2.1 ++ c.2.2.2.1).all fun k => queryFree k.msg && (nowKinds k.msg).isEmpty

/-- The page of CREATE TABLE: OR REPLACE cannot replace a table with one of a different kind of partitioning; drop the table first. dbt drops it when
the clustering differs as well (dbt-bigquery 1.12.5, `is_replaceable`), so both are compared.

意味: `t` は、いまあるテーブルについて分かっていること、`new` は、それを CREATE OR REPLACE で置き換えるテーブルの、分割とクラスタ化。違うか、違わないと分からないとき、断る理由。 -/
def splitReason (t : ScopeTable) (new : Option SplitForm) : Option String :=
  if t.split.isSome && decide (t.form = new) then none
  else some (t.name ++ ", which is there with another partitioning or clustering, or with one that is not known: BigQuery refuses to replace a table by one with another partitioning or clustering, except in some cases of COPY, which Flowtract does not tell apart")

/-- 意味: CREATE TABLE の文が作るテーブルの名前。 -/
def RawTable.name (c : RawTable) : String := pathName c.1.1.2.1

/-- 意味: CREATE TABLE の文の、OR REPLACE と IF NOT EXISTS の有無を表す語。 -/
def RawTable.mode (c : RawTable) : String := c.1.1.2.2.2

/-- Without LIKE the answer has a table reference without a name (`RawLike`).

意味: CREATE TABLE の文に、LIKE、COPY、CLONE の元が書かれていること。 -/
def RawTable.copies (c : RawTable) : Bool := c.1.2.2.2.2.2.1.any (·.1.isSome) || c.2.1.1.isSome || c.2.1.2.isSome

/-- 意味: CREATE TABLE の文が作るテーブルの、分割とクラスタ化。`t` は、LIKE、COPY、CLONE の元について分かっていること。文に書かれた方を使い、書かれていない方は、元のものを引き継ぐ。COPY と CLONE では、書いた文を解析器が拒む（BigQuery も拒む）。
右は、どの実行でも同じこと。 -/
def RawTable.laidAfter (c : RawTable) (t : ScopeTable) : SplitForm × Bool :=
  let w := splitOf c
  if c.copies && (w.1.isEmpty || w.2.isEmpty) then
    (((if w.1.isEmpty then t.laid.1.1 else w.1, if w.2.isEmpty then t.laid.1.2 else w.2), t.laid.2), c.steady && t.steady)
  else ((w, none), c.steady)

/-- 意味: CREATE TABLE の文が作るテーブルの、分割とクラスタ化（`RawTable.laidAfter`）。実行ごとに違いうるなら「なし」。 -/
def RawTable.splitAfter (c : RawTable) (t : ScopeTable) : Option SplitForm := if (c.laidAfter t).2 then some (c.laidAfter t).1 else none

mutual
/-- 意味: 式の中に書かれた名前。列の名前は、すべて入る。関数などの名前も入るので、列でないものを含みうる。 -/
def namesIn : Msg → List String
  | .mk _ fs => namesInF fs
def namesInF : List (String × List Val) → List String
  | [] => []
  | (f, vs) :: rest => namesInV (f == "name") vs ++ namesInF rest
def namesInV (named : Bool) : List Val → List String
  | [] => []
  | .msg m :: vs => namesIn m ++ namesInV named vs
  | .str s :: vs => (if named then [s] else []) ++ namesInV named vs
  | _ :: vs => namesInV named vs
end

/-- 意味: 分割の式が、整数の範囲で分けるもの（`RANGE_BUCKET`）であること。ほかの分割の式は、日付か時刻で分ける。 -/
def Kept.isRange (k : Kept) : Bool := (namesIn k.msg).contains "GoogleSQL:range_bucket"

/-- 意味: 整数の範囲で分ける式 `RANGE_BUCKET(列, 境目)` の、境目の式。ほかの式では「なし」。 -/
def Kept.bounds? (k : Kept) : Option Msg :=
  match hoursFromNow.call? k.msg with
  | some ("GoogleSQL:range_bucket", [_, a]) => some a
  | _ => none

/-- 意味: 式が整数の定数なら、その値。 -/
def writtenNumber? (m : Msg) : Option Int := match hoursFromNow.literal? m >>= (·.get? "int64_value") with | some [.int i] => some i | _ => none

/-- 意味: 境目の式 `GENERATE_ARRAY(start, end, interval)` のうち、数で書かれていないものの名前。 -/
def unseenBounds (a : Msg) : List String :=
  ((["start", "end", "interval"].zip (((hoursFromNow.call? a).map (·.2)).getD [])).filter fun x => (writtenNumber? x.2).isNone).map (·.1)

/-- 意味: 境目の式 `GENERATE_ARRAY(始まり, 終わり, 幅)` に数で書かれた、始まり、終わり、幅（書かれていなければ 1）。数で書かれていなければ「なし」。 -/
def boundNumbers? (a : Msg) : Option (Int × Int × Int) :=
  match hoursFromNow.call? a with
  | some ("GoogleSQL:generate_array", args) => match args.map writtenNumber? with
    | [some x, some y] => some (x, y, 1)
    | [some x, some y, some i] => some (x, y, i)
    | _ => none
  | _ => none

/-- 意味: 式が列の名前一つなら、その列の型。 -/
def namedType? (m : Msg) : Option Ty := do
  ((ty.parse (← oneMsg (← oneMsg (← oneMsg m "resolved_column_ref_node") "column") "type")).toOption)

/-- The analyzer accepts any type that can be grouped by; BigQuery does not (observed 2026-12-26 for a STRING column).

意味: 分割の式が、`partitionForms` の形（BigQuery の文書にある形のうち、取り込みの時刻のものを除いたもの）のどれかで、列の型もそのとおりであること。解析器の答えのままの式について言う（`partitionReasons`）。 -/
def partitionForm (m : Msg) : Bool :=
  let typed (x : PartitionForm) (c : Msg) : Bool := x.types.any fun t => namedType? c == some (.simple t)
  let unit (p : Msg) (us : List Schema.PartitionUnit) : Bool := match hoursFromNow.literal? p >>= (·.get? "enum_value") with
    | some [.int i] => us.any fun u => Core.TimePart.all.any fun q => i == q.num && q.text == u.name
    | _ => false
  partitionForms.rule.any fun x => match x.fn with
    | none => typed x m
    | some f => match hoursFromNow.call? m with
      | some (g, c :: rest) => g == "GoogleSQL:" ++ f.toLower && typed x c && (match x.arg, rest with
        | .alone, [] | .range, [_] => true
        | .unit us, [p] => unit p us
        | _, _ => false)
      | _ => false

/-- 意味: `CLUSTER BY` に書ける型（`Adapter.clusterTypes` と同じ、BigQuery の文書の一覧）。 -/
def clusterable : Ty → Bool
  | .simple k => ["BIGNUMERIC", "BOOL", "DATE", "DATETIME", "GEOGRAPHY", "INT64", "NUMERIC", "STRING", "TIMESTAMP"].contains k
  | .range _ => true
  | _ => false

/-- 意味: CREATE TABLE に書かれた主キーを断る理由。`NOT ENFORCED` の無いもの、設定のあるもの、キーにできない列のもの（`keyColumnFault?`）。 -/
def keyReasons (c : RawTable) : List ReadRefusal :=
  match c.1.2.2.2.1 with
  | none => []
  | some (_, os, unenforced, _, names) =>
    (if unenforced.getD false && os.isEmpty then [] else [.value "script" "PRIMARY KEY" "a key without NOT ENFORCED, which BigQuery refuses, or with options" "PRIMARY KEY … NOT ENFORCED"]) ++
      ((keyColumnFault? (c.1.2.2.1.map fun (d : RawColumn) => (d.1, d.2.1.sql?)) names).toList.map fun why => .value "script" "PRIMARY KEY" why keyUsable)

/-- 意味: 新しいテーブルの分割とクラスタ化を、列の型と数から断る理由。2 つ以上の分割の式、4 つを超えるクラスタ化の列、列の名前でないか、
クラスタ化に使えない型のもの。 -/
def layoutReasons (c : RawTable) : List ReadRefusal :=
  (if c.2.2.1.length ≤ 1 then [] else [.value "script" "PARTITION BY" "more than one expression, which BigQuery refuses" "one expression"]) ++
  (if c.2.2.2.1.length ≤ 4 then [] else [.value "script" "CLUSTER BY" "more than 4 columns, which BigQuery refuses" "at most 4 columns"]) ++
  if c.2.2.2.1.all fun k => (namedType? k.msg).any clusterable then [] else
    [.value "script" "CLUSTER BY" "something else than a column, or a column of a type that BigQuery does not cluster by"
      "columns of the types BIGNUMERIC, BOOL, DATE, DATETIME, GEOGRAPHY, INT64, NUMERIC, RANGE, STRING, TIMESTAMP"]

/-- 意味: 新しいテーブルの分割とクラスタ化の式を断る理由。2 度挙げたクラスタ化の列と、整数の範囲のうち、境目を `GENERATE_ARRAY` で書いていないものと、BigQuery がどの実行でも受け付けないもの（`rangeProblem`）。 -/
def rangeReasons (c : RawTable) : List ReadRefusal :=
  (if (splitOf c).2.Nodup then [] else [.value "script" "CLUSTER BY" "a column named twice, which BigQuery refuses" "each column once"]) ++
  (c.2.2.1.filterMap (·.bounds?)).filterMap fun a =>
    if !(hoursFromNow.call? a).any (·.1 == "GoogleSQL:generate_array") then
      some (.value "script" "PARTITION BY RANGE_BUCKET" "bounds that are not written with GENERATE_ARRAY" "GENERATE_ARRAY(start, end, interval)")
    else if (((hoursFromNow.call? a).map (·.2)).getD []).any constantNull then
      some (.value "script" "PARTITION BY RANGE_BUCKET" "GENERATE_ARRAY with NULL, which BigQuery refuses" "whole numbers")
    else (boundNumbers? a).bind fun (x, y, i) => (rangeProblem x y i).map fun why =>
      .value "script" "PARTITION BY RANGE_BUCKET" (why ++ ": BigQuery refuses the statement") "an interval greater than 0, an end greater than the start, at most 10,000 ranges"

/-- 意味: 新しいテーブルの分割の境目が、数で書かれていないとき（スクリプトの変数など）、外で確認する前提の文。どれが数で書かれていないかを挙げる。 -/
def rangeNotes (c : RawTable) : List String :=
  match (c.2.2.1.filterMap (·.bounds?)).filter fun a => (boundNumbers? a).isNone with
  | [] => []
  | as => ["The table " ++ pathName c.1.1.2.1 ++ " is partitioned by the ranges GENERATE_ARRAY(start, end, interval), in which these are not written as numbers: " ++
      ", ".intercalate (as.flatMap unseenBounds) ++ ". Confirm outside that at every run the start, the end and the interval are not NULL, the interval is greater than 0, the end is greater than the start, and there are at most 10,000 ranges; otherwise BigQuery refuses the statement."]

/-- 意味: 設定 `os` が、分割の期限を付けること。NULL は、期限が無いことを言う。 -/
def agesPartitions (os : List RawOption) : Bool := os.any fun o => expiresPartitions o && !o.2.2.1.isNull

/-- 意味: 文が分割の期限を書き（`timed`）、テーブルが、日付か時刻で分割されていないと分かるとき、断る理由。`what` は文の種類、`laid` は、テーブルの分割とクラスタ化のうち分かっているもの。 -/
def expiryReasons (what : String) (timed : Bool) (laid : SplitForm) : List ReadRefusal :=
  if timed && (laid.1.1.isEmpty && laid.2.isNone || laid.1.1.any (·.isRange)) then
    [.value "script" what "partition_expiration_days for a table that is not partitioned by a date or a time, which BigQuery refuses" "PARTITION BY with a date or a time, or no such option"] else []

/-- BigQuery refuses `require_partition_filter` for a table without partitions, and `partition_expiration_days` for one that is not partitioned by a date or a time, also
where the partitioning comes from the source of a COPY. CREATE TABLE takes the expiration NULL there, ALTER TABLE does not (observed 2026-12-26).

意味: 文に書かれた設定 `os` が分割を求めるのに、作るテーブルがそのように分割されていないと分かるとき、断る理由。`laid` は、作るテーブルの分割とクラスタ化のうち分かっているもの。 -/
def splitReasons (os : List RawOption) (laid : SplitForm) : List ReadRefusal :=
  (if demandsFilter os && laid.1.1.isEmpty && laid.2.isNone then
    [.value "script" "CREATE TABLE" "require_partition_filter for a table without PARTITION BY, which BigQuery refuses" "PARTITION BY, or no such option"] else []) ++ expiryReasons "CREATE TABLE" (agesPartitions os) laid

/-- 意味: CREATE TABLE の文が、名前 `name` のテーブルを作り始めるときに見えるもの。設定 `options` が求める前提を加える。 -/
def Scope.began (s : Scope) (name : String) (options : List RawOption) : Scope :=
  let s := s.fades name options
  if demandsFilter options then { s with notes := s.notes ++ [filterNote name] } else s

/-- **The name of a temporary table of an earlier job is not used again.** A temporary table ends with its job, so BigQuery lets a later job make another one of this name. The read statements have
one state for all jobs of a node, in which the earlier table would still stand, and no proof covers a second table under the name.

意味: 文 `what` が作るか消すテーブルの名前 `name` が、同じノードの前のジョブの一時テーブルの名前なら、断る。 -/
def Scope.unended (s : Scope) (what name : String) : V Unit :=
  if s.ended.contains name then notCovered what (name ++ ", the name of a temporary table of an earlier job of the same node") "another name for the temporary table in each job" else .ok ()

theorem Scope.unended_ok {s : Scope} {what name : String} {u : Unit} (h : s.unended what name = .ok u) : name ∉ s.ended := by
  unfold Scope.unended at h
  split at h
  · cases h
  · next h1 => simpa using h1

/-- 意味: CREATE TABLE が作るのが、一時テーブルかどうか。 -/
def createTemp : String → V Bool
  | "CREATE_TEMP" => .ok true
  | "CREATE_DEFAULT_SCOPE" => .ok false
  | x => refuse (.value "ResolvedCreateStatementProto" "create_scope" x "CREATE_TEMP and CREATE_DEFAULT_SCOPE")

/-- 意味: CREATE TABLE、CREATE OR REPLACE TABLE、CREATE TABLE IF NOT EXISTS のどれか。 -/
def createMode : String → V CreateMode
  | "CREATE_DEFAULT" => .ok .new
  | "CREATE_OR_REPLACE" => .ok .replace
  | "CREATE_IF_NOT_EXISTS" => .ok .keep
  | x => refuse (.value "ResolvedCreateStatementProto" "create_mode" x "CREATE_DEFAULT, CREATE_OR_REPLACE and CREATE_IF_NOT_EXISTS")

/-- 意味: 置き換えるテーブルの分割とクラスタ化が同じことを求める文（`asks`）で、`name` という名前のテーブルがあるなら、`new` がその分割とクラスタ化と同じであることを確かめる。 -/
def Scope.replaces (s : Scope) (asks : Bool) (name : String) (new : Option SplitForm) : V Unit :=
  match asks, (s.table? name).bind (splitReason · new) with
  | true, some r => notCovered "CREATE OR REPLACE TABLE" r "a table with the same partitioning and clustering (write DROP TABLE before the statement; for a declared table whose rows expire, which has to stay, write TRUNCATE TABLE and INSERT instead of the statement)"
  | _, _ => .ok ()

/-- 意味: CREATE TABLE の文の後で、覚えておくものを加えた範囲。文が、置き換えるテーブルの分割とクラスタ化が同じことを求め（`asks`）、テーブル `name` が、一時テーブルでも、スクリプトが作ったか消したものでもなければ、
スクリプトの前から在るかもしれない。 -/
def Scope.replacing (s : Scope) (asks temp : Bool) (name : String) (new : Option SplitForm) : Scope :=
  { s with replaced := s.replaced ++ if asks && !temp && (s.table? name).isNone && !s.dropped.contains name then [(name, new)] else [] }

/-- 意味: 文が、分割とクラスタ化 `laid` のテーブルに、絞り込みの必須化（`filter`）か分割の期限（`timed`）を付けるとき、引き継いだ元のテーブルが分割されていることを、後で確かめるものに加えた範囲。分割が文に書かれているか、スクリプトの中の
テーブルから分かるなら、加えるものは無い（`splitReasons` と `expiryReasons` が調べる）。 -/
def Scope.needing (s : Scope) (filter timed : Bool) (laid : SplitForm) : Scope :=
  { s with assumed := s.assumed ++ match laid with
    | (([], _), some source) => (if filter then [(source, (true, none), [.split false])] else []) ++ if timed then [(source, (true, none), [.split true])] else []
    | _ => [] }

/-- BigQuery creates no view in a job that has a temporary function, used or not (observed 2026-12-26), and none that reads a variable or a temporary table: the definition outlives the job.
The tables of variables have names with `@` and without a dot.

意味: 文 `c` がビューを作るなら、それを断る理由。スクリプトが前に作った、保存した行を持たないものと同じ名前で、別の種類のものを作る文も断る。 -/
def Scope.viewReasons (s : Scope) (c : RawTable) : List ReadRefusal :=
  let what := "CREATE VIEW"
  let options := c.1.2.1.map (·.2.1)
  ((if c.view then (s.makeFault? .view c.name c.mode).or (if (s.object? c.name).isNone && (s.table? c.name).isSome then some (c.name ++ ", which is a table here", "another name; BigQuery replaces a table only by a table") else none)
    else s.objectOf c.name).toList.map fun (a, b) => .value "script" (if c.view then what else "CREATE TABLE") ("of " ++ a) b) ++
  if !c.view then [] else
    (if c.1.1.2.2.1 == "CREATE_DEFAULT_SCOPE" then [] else [.value "script" what "TEMP" "a view that stays"]) ++
    (if c.mode == "CREATE_IF_NOT_EXISTS" then [.value "script" what "IF NOT EXISTS, which leaves whatever has this name already, a view with another definition included" "CREATE OR REPLACE VIEW"] else []) ++
    ((options.filter (!(describingOptions ++ ["expiration_timestamp"]).contains ·)).map fun o => .value "script" what ("the option " ++ o) (acceptedInstead (describingOptions ++ ["expiration_timestamp as a number of hours from now"]) o)) ++
    ((s.callable.filter fun f => (lastingParts? f).isNone).map fun f => .value "script" what ("in a script with the temporary function " ++ f ++ ": BigQuery creates no view in such a job") "a function that stays, or the expression itself") ++
    (((c.2.2.2.2.toList.flatMap fun q => q.2.2.mentions).filter fun t => !t.toList.contains '.').map fun t => .value "script" what ("a query that reads " ++ t ++ ", a variable or a temporary table, which ends with the job") "tables project.dataset.table")

/-- 意味: CREATE VIEW の文 `c` についての、外で確認する前提の文。ほかの文では無い。 -/
def viewNotes (c : RawTable) : List String := if c.view then [viewNote c.name] else []

/-- 意味: CREATE TABLE の文。制限のある列を持つ `CREATE TABLE … AS` は、空のテーブルを作って行を加える 2 つの文にする。問い合わせがその
テーブルを読むときは、2 つに分けると意味が変わるので断る。 -/
def Scope.createOf (s : Scope) (c : RawTable) : V (List Command × Scope) := do
  let ((_, path, scope, mode), options, written, _, _, like, _) := c.1
  let source? ← likeName like
  -- the definitions of LIKE have the pseudo columns of the source as well
  let defs := if source?.isSome then written.filter fun d => !Schema.reservedName d.1 else written
  let name := pathName path
  let temp ← createTemp scope
  let mode ← createMode mode
  -- the tables of variables have names with `@` (`Scope.varTable`); BigQuery allows none in the name of a table
  if name.toList.contains '@' || temp && (path.length != 1 || name.toList.contains '.') then
    notCovered (if temp then "CREATE TEMP TABLE" else "CREATE TABLE") name <| if !temp then "a name without @" else "a name of one part, without @, without _SESSION and without a dataset, under which the later statements read the table"
  if !temp && (Analyzer.nameParts? name).isNone then
    notCovered "CREATE TABLE" name "a name project.dataset.table, or CREATE TEMP TABLE with a name of one part"
  -- BigQuery refuses it: "OPTIONS on temporary tables are not supported" (observed 2026-12-26)
  withReasons (s.viewReasons c ++ optionReasons options ++ (if temp && !options.isEmpty then [.value "script" "CREATE TEMP TABLE" "OPTIONS" "a temporary table without OPTIONS, which BigQuery refuses there"] else []) ++ rangeReasons c ++ layoutReasons c ++ keyReasons c ++
    defs.flatMap columnReasons) (.ok ())
  let _ ← s.unended (if temp then "CREATE TEMP TABLE" else "CREATE TABLE") name
  let s := s.began name options
  let even := roundingOf "default_rounding_mode" options
  let written ← mapV (columnLimit even) defs
  let cols := defs.map fun d => d.2.2.2.2.1
  let shape := defs.map fun d => (d.1, d.2.1)
  if shape ≠ cols.map (fun c => (c.name, c.type)) then refuse (.inconsistent "ResolvedColumnDefinitionProto" "a column with two names or types")
  if let some (a, b) := LetterCase.sameLetters? (shape.map (·.1)) then
    notCovered "CREATE TABLE" ("the columns " ++ a ++ " and " ++ b ++ ", which differ at most in the case of letters") "names that differ in more; BigQuery refuses a table that has both"
  -- LIKE, COPY and CLONE take over the partitioning and the clustering of their source; LIKE may state its own
  let split := c.splitAfter
  -- CREATE OR REPLACE … CLONE replaces a table of any partitioning, COPY does not (observed 2026-12-26)
  let asks := decide (mode = .replace) && c.2.1.1.isNone
  let agree (t : ScopeTable) : V Unit := withReasons (splitReasons options (c.laidAfter t).1) (s.replaces asks name (split t))
  let made (s : Scope) (t : ScopeTable) : Scope := if mode = .keep && (s.table? name).isSome then s else
    ((s.needing (demandsFilter options) (agesPartitions options) (c.laidAfter t).1).replacing asks temp name (split t)).withTable (t.optioned options (c.laidAfter t))
  match c.2.1.1.or c.2.1.2 with
  | some source =>
    let what := if c.2.1.1.isSome then "CREATE TABLE CLONE" else "CREATE TABLE COPY"
    if temp then notCovered what "a temporary table" "a table that stays"
    else if !defs.isEmpty || source?.isSome || c.2.2.2.2.isSome then refuse (.inconsistent "ResolvedCreateTableStmtProto" "a copy with columns or a query of its own")
    else match source with
      | .table h n _ is =>
        if is ≠ List.range h.all.length then refuse (.inconsistent "ResolvedTableScanProto" ("not every column of " ++ n))
        else do
          let copied := h.all.filter fun c => !Schema.reservedName c.name
          let (t, s) ← s.inherited what name n (copied.map fun c => (c.name, c.type)) options
          let _ ← agree t
          .ok ([.create name mode temp ⟨copied.map fun c => (c.name, c), .table h n copyAlias is, false⟩], made s t)
      | _ => notCovered what "a source that is no table" "a table, without FOR SYSTEM_TIME"
  | none => do
    let (t, s) ← (match source? with
      | some source =>
        if written.any (· ≠ {}) || defs.any fun d => d.2.2.2.2.2.isSome then refuse (.inconsistent "ResolvedCreateTableStmtBaseProto" "LIKE with limits of its own")
        -- BigQuery refuses it: "only allowed if the source table is a temporary table" (observed 2026-12-26)
        else if temp && (Analyzer.nameParts? source).isSome then notCovered "CREATE TEMP TABLE LIKE" ("the table " ++ source ++ ", which is not temporary: BigQuery refuses it") "a temporary table as the source, or CREATE TEMP TABLE with its columns"
        else s.inherited "CREATE TABLE LIKE" name source shape options
      | none => .ok (⟨name, shape, written, true, defs.map RawColumn.initial, even, some false, false, (([], []), none), false, none⟩,
          { s with notes := s.notes ++ roundingNotes name ((shape.map (·.1)).zip written) }) : V (ScopeTable × Scope))
    let _ ← agree t
    let limits := t.limits
    let limited := limits.any (· ≠ {})
    let after := made s t
    match c.2.2.2.2 with
    | none => .ok ([.empty name mode temp cols], after)
    | some (out, _, scan) =>
      if out.map (·.2.type) ≠ cols.map (·.type) then refuse (match out.find? (·.2.type.sql?.isNone) with
        | some x => .noValueRead x.2.table x.2.name x.2.type.show
        | none => .inconsistent "ResolvedCreateTableAsSelectStmtProto" "the query does not give the columns of the table")
      else if !limited then .ok ([.create name mode temp ⟨(cols.map (·.name)).zip (out.map (·.2)), scan, false⟩], after)
      else if mode = .keep then notCovered "CREATE TABLE IF NOT EXISTS" "a column with NOT NULL, a length or a precision" "no such column together with a query"
      else if !scan.only (· != name) then notCovered "CREATE TABLE" ("reads the table " ++ name ++ " that it replaces, with NOT NULL, a length or a precision") "another table"
      else .ok ([.empty name mode temp cols, .dml ⟨name, cols, limits⟩ (.insert [(scan, (out.zip limits).map fun (o, l) => l.rounded o.2.type (.col o.2 false))])], after)

/-- 意味: CREATE FUNCTION に書かれた言語が JavaScript であること。 -/
def isJavaScript (language : String) : Bool := language.toLower == "js"

/-- 意味: シグネチャの、引数の型。型の無い引数があれば「なし」。 -/
def parameterTypes? (signature : Msg) : Option (List Ty) :=
  ((signature.get? "argument").getD []).mapM fun
    | .msg a => match a.get? "kind", oneMsg a "type" with
      | some [.enum "ARG_KIND_EXPR_FIXED"], some t => (ty.parse t).toOption
      | _, _ => none
    | _ => none

/-- 意味: 関数の引数 `name` を読む式。 -/
def argumentRead (name : String) (type : Msg) : Msg :=
  exprMsg "resolved_argument_ref_node" (.mk "googlesql.ResolvedArgumentRefProto" [("parent", [.msg (typedMsg type)]), ("name", [.str name])])

/-- 意味: 名前 `call.1` と番号 `call.2` の関数を、引数 `names` のすべてを順に渡して呼び出す式。 -/
def codeBody (call : String × Int) (names : List String) (types : List Ty) (r : Ty) : Msg :=
  let ts := types.map ty.write
  callMsg call.1 ts ((names.zip ts).map fun p => argumentRead p.1 p.2) (ty.write r) false call.2

/-- 意味: `library` に書いた値の、ファイルの場所。文字列か、文字列の配列で書かれていなければ「なし」。 -/
def places? (m : Msg) : Option (List String) := do
  let v ← oneMsg (← oneMsg (← oneMsg m "resolved_literal_node") "value") "value"
  match v.get? "string_value", oneMsg v "array_value" with
  | some [.str s], none => some [s]
  | none, some a => ((a.get? "element").getD []).mapM fun
    | .msg e => match e.get? "string_value" with
      | some [.str s] => some s
      | _ => none
    | _ => none
  | _, _ => none

/-- 意味: JavaScript の関数が読み込むファイルの場所。書かれた順。`library` と `description` のほかの項目があれば「なし」。 -/
def libraries? (options : List RawOption) : Option (List String) :=
  match options.filter fun o => o.2.1 != "description" with
  | [] => some []
  | [(_, "library", v, _)] => places? v.msg
  | _ => none

/-- 意味: `rest` の前に、`xs` のそれぞれについて 1 行、語 `word` とその文字列を置いたもの。 -/
def headed (word : List Char) (xs : List String) (rest : List Char) : List Char := xs.flatMap (fun x => word ++ x.toList ++ ['\n']) ++ rest

/-- Lines that begin with a word are read back, when none of them has a line break and what follows does not begin with the word. -/
theorem headed_inj {word : List Char} : ∀ {xs ys : List String} {c d : List Char}, (∀ x ∈ xs, '\n' ∉ x.toList) → (∀ y ∈ ys, '\n' ∉ y.toList) →
    ¬word <+: c → ¬word <+: d → headed word xs c = headed word ys d → xs = ys ∧ c = d
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], y :: ys, c, d, _, _, hc, _, h => absurd ⟨y.toList ++ ['\n'] ++ headed word ys d, by rw [show c = _ from h]; simp [headed]⟩ hc
  | x :: xs, [], c, d, _, _, _, hd, h => absurd ⟨x.toList ++ ['\n'] ++ headed word xs c, by rw [show d = _ from h.symm]; simp [headed]⟩ hd
  | x :: xs, y :: ys, c, d, hx, hy, hc, hd, h => by
    have e : x.toList ++ '\n' :: headed word xs c = y.toList ++ '\n' :: headed word ys d := by
      refine List.append_cancel_left (as := word) ?_
      simpa [headed] using h
    have first : ∀ {a b x y : List Char}, '\n' ∉ a → '\n' ∉ b → a ++ '\n' :: x = b ++ '\n' :: y → a = b ∧ x = y := by
      intro a
      induction a with
      | nil => intro b x y _ hb h; cases b with
        | nil => exact ⟨rfl, (List.cons.inj h).2⟩
        | cons z b => exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) hb
      | cons w a ih => intro b x y ha hb h; cases b with
        | nil => exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) ha
        | cons z b =>
          obtain ⟨h1, h2⟩ := List.cons.inj h
          obtain ⟨h3, h4⟩ := ih (fun h => ha (.tail _ h)) (fun h => hb (.tail _ h)) h2
          exact ⟨by rw [h1, h3], h4⟩
    obtain ⟨h1, h2⟩ := first (hx x (.head _)) (hy y (.head _)) e
    obtain ⟨h3, h4⟩ := headed_inj (fun p h => hx p (.tail _ h)) (fun p h => hy p (.tail _ h)) hc hd h2
    exact ⟨by rw [String.toList_inj.1 h1, h3], h4⟩

/-- 意味: 読み込むファイルが `places`、引数の名前が `names`、コードが `code` の関数の、契約の目印。ファイルごとに 1 行 `library 場所`、引数ごとに 1 行 `parameter 名前` を、
それぞれ書かれた順に置き、その後にコードをそのまま続ける。コードは引数を名前で読むので、名前か順序が変われば別の関数である。 -/
def codeKey (places names : List String) (code : List Char) : List Char := headed "library ".toList places (headed "parameter ".toList names code)

/-- 意味: 目印から、ファイル、引数の名前、コードが 1 通りに分かること。場所と名前に改行が無く、コードが `library ` でも `parameter ` でも始まらない。 -/
def Keyed (places names : List String) (code : List Char) : Prop :=
  (∀ p ∈ places, '\n' ∉ p.toList) ∧ (∀ n ∈ names, '\n' ∉ n.toList) ∧ ¬"library ".toList <+: code ∧ ¬"parameter ".toList <+: code

instance (places names : List String) (code : List Char) : Decidable (Keyed places names code) := by unfold Keyed; infer_instance

/-- The lines of the parameters are not taken for those of files. -/
theorem keyed_rest {ps ns : List String} {c : List Char} (h : Keyed ps ns c) : ¬"library ".toList <+: headed "parameter ".toList ns c := by
  cases ns with
  | nil => exact h.2.2.1
  | cons n ns =>
    rintro ⟨t, e⟩
    have := congrArg List.head? e
    simp [headed] at this

/-- **A contract about one code with its files and the names of its parameters is never used for another.**

題名: 読み込むファイルか、引数の名前か、その順序か、コードが違えば、契約の目印も違う

変数:
* `ps`、`qs` — 2 つの関数が読み込むファイルの場所
* `ns`、`ms` — 2 つの関数の引数の名前
* `c`、`d` — 2 つの関数のコード -/
theorem codeKey_inj {ps qs ns ms : List String} {c d : List Char} (hc : Keyed ps ns c) (hd : Keyed qs ms d) (h : codeKey ps ns c = codeKey qs ms d) :
    ps = qs ∧ ns = ms ∧ c = d :=
  have ⟨h1, h2⟩ := headed_inj hc.1 hd.1 (keyed_rest hc) (keyed_rest hd) h
  have ⟨h3, h4⟩ := headed_inj hc.2.1 hd.2.1 hc.2.2.2 hd.2.2.2 h2
  ⟨h1, h3, h4⟩

/-- 意味: JavaScript の一時的な関数の、契約の目印。読めない項目があるか、目印からファイルと引数の名前とコードが 1 通りに分からなければ「なし」。 -/
def codeKey? (names : List String) (options : List RawOption) (code : String) : Option String :=
  (libraries? options).bind fun ps => if Keyed ps names code.toList then some (String.ofList (codeKey ps names code.toList)) else none

/-- 意味: 関数を作る文の、`determinism_level` の値が、同じ引数でも結果が変わりうると述べていること。書いていないか、`DETERMINISTIC` なら、そうでない。 -/
def saysVaries (determinism : Option String) : Bool :=
  determinism.any fun d => !["DETERMINISM_UNSPECIFIED", "DETERMINISM_DETERMINISTIC"].contains d

/-- **A temporary function in JavaScript with a contract is read as a function whose body calls what the contract is about.** So everything that holds for the body of a function in SQL
(how often an argument is computed, which columns it reads) holds here, too, and the contract says what the call returns and when it fails.

意味: スクリプトの文。JavaScript の一時的な関数を作る文で、その名前、本体、引数の名前、読み込むファイル、型についての契約があれば、本体を、契約の相手をすべての引数で呼び出す式に置き換える。ほかの文は、そのまま返す。 -/
def RawStmt.coded (env : Env) (node : String) : RawStmt → RawStmt
  | .function ((u, path, scope, mode), explicit, type, names, signature, v, language, code, parts, body, rest) =>
    match (if isJavaScript language && scope == "CREATE_TEMP" then code.bind (codeKey? names rest.1) else none), parameterTypes? signature.msg with
    | some c, some ts =>
      match env.codes node (pathName path) c ts type (saysVaries rest.2.2.1) with
      | some call => .function ((u, path, scope, mode), explicit, type, names, signature, v, "SQL", code, parts, some ⟨codeBody call names ts type⟩, [], rest.2.1, none, rest.2.2.2)
      | none => .function ((u, path, scope, mode), explicit, type, names, signature, v, language, code, parts, body, rest)
    | _, _ => .function ((u, path, scope, mode), explicit, type, names, signature, v, language, code, parts, body, rest)
  | st => st

/-- **The words of an ASSERT say nothing about who wrote it.** Behind this only a statement of Flowtract's own has a description.

意味: スクリプトの文。`own` でなければ、ASSERT の説明を除いたもの。説明は、文のすることを変えない。 -/
def RawStmt.told (own : Bool) : RawStmt → RawStmt
  | .assert e d => .assert e (if own then d else none)
  | st => st

/-- 意味: 関数を定義する文が、本体を読めない理由。無ければ「なし」。 -/
def opaqueFunction? (language : String) (names : List String) (code : Option String) (signature : Msg) (body : Option Kept) : Option (String × String) :=
  if language ≠ "SQL" then some ("the language " ++ language, "SQL")
  else if !((signature.get? "argument").getD []).all (fun
    | .msg a => match a.get? "kind", oneMsg a "type" with
      | some [.enum "ARG_KIND_EXPR_FIXED"], some _ => true
      | _, _ => false
    | _ => false) then
    some ((code.bind (unexpanded? names)).elim ("a parameter without a type, and a body that is not in the answer", "parameters with a type") fun x => ("a parameter without a type, and " ++ x.1, "parameters with a type, or " ++ x.2))
  else match body with
    | none => some ("no resolved body", "a body whose type is known")
    | some e => if queryFree e.msg then none else some ((code.bind (unexpanded? names)).getD ("a query in the body that reads a table, or a variable of the script", "an expression of the parameters"))

/-- **CREATE FUNCTION.** A temporary function lives as long as the job. A function that stays (`CREATE OR REPLACE FUNCTION p.d.f`) is seen by the later jobs too, and by other
nodes, before whose statements this one is put (`Adapter.linkFunctions`). If the body of such a function cannot be read, the statement is passed over, because it changes no
row: a call then needs an external contract. A temporary function in JavaScript with a contract for its code arrives here with a call
of the contract's function as its body (`RawStmt.coded`); without one its statement is refused.
A function with a parameter of `ANY TYPE`, or with a query in its body, is kept with the text of its body (`ScopeTemplate`), which the analyzer resolves at every call.
For typed parameters this gives the body that CREATE FUNCTION resolved: the arguments are coerced to the types first, the body to the stated result type in the same way, and what
CREATE FUNCTION knows beyond that, the result type while it resolves the body, only lets a constructor in braces without a type be accepted (upstream resolver_expr.cc, `inferred_type`). If it stays after the job and has an
external contract, the contract is used and the body is not read (`Script.Item.read`): whether the body can be read is known only at a call.

`CREATE FUNCTION` without `OR REPLACE` fails when the function is there, so at every run but the first; with `IF NOT EXISTS` the function may be an older one.

意味: CREATE FUNCTION の文。関数を、後の文から見えるようにする。文は何も書かない。 -/
def Scope.functionOf (s : Scope) (f : RawFunction) : V (List Command × Scope) := do
  let ((_, path, scope, mode), stated, type, names, signature, aggregate, language, code, parts, body, options, _, determinism, _) := f
  let name := pathName path
  -- BigQuery has DETERMINISTIC for functions in JavaScript only; it promises nothing here, a contract does
  if language = "SQL" && determinism.any (· != "DETERMINISM_UNSPECIFIED") then
    notCovered "CREATE FUNCTION" ("DETERMINISTIC or NOT DETERMINISTIC of the function " ++ name ++ " in SQL") "the function without these words"
  if language = "SQL" && code.isNone then notCovered "CREATE FUNCTION" ("the function " ++ name ++ " without the text of its body in the analyzer's answer") "an SQL function with its body"
  if language = "SQL" && code.any readsSystem then
    notCovered "CREATE FUNCTION" ("a system variable (@@…) in the body of " ++ name ++ "; BigQuery does not allow it either") "the value as an argument of the function"
  -- the body of a function in another language is not read, so that a contract answers for its options too
  if let some o := options.find? (fun o => language == "SQL" && o.2.1 != "description") then
    notCovered "CREATE FUNCTION" ("the option " ++ o.2.1 ++ " of the function " ++ name) "the option description"
  let lasting := scope != "CREATE_TEMP"
  if lasting && (scope != "CREATE_DEFAULT_SCOPE" || (lastingParts? name).isNone) then
    notCovered "CREATE FUNCTION" ("the function " ++ name) "CREATE TEMP FUNCTION, or a function named project.dataset.name"
  if !lasting && (lastingParts? name).isSome then notCovered "CREATE TEMP FUNCTION" ("the name " ++ name) "a name without a project and a dataset"
  if lasting && mode != "CREATE_OR_REPLACE" then
    notCovered "CREATE FUNCTION" ("the function " ++ name ++ ", which stays after the script, without OR REPLACE") "CREATE OR REPLACE FUNCTION, so that every run leaves this definition"
  -- The documentation shows OR REPLACE for a temporary function too, but BigQuery refused it, and a second definition of a name as well, which the documentation
  -- does not mention (observed once each, 2026-12-26).
  if !lasting && mode != "CREATE_DEFAULT" then
    notCovered "CREATE FUNCTION" "OR REPLACE (documented, but BigQuery refused it for a temporary function when observed) or IF NOT EXISTS" "CREATE TEMP FUNCTION, once for each name"
  if !lasting then
    if let some g := s.callable.find? (sameName · name) then
      notCovered "CREATE FUNCTION" (if g = name then "a second temporary function " ++ name ++ "; BigQuery refused the same name again when observed"
        else "the temporary functions " ++ g ++ " and " ++ name ++ ", whose names differ only in capital and small letters; BigQuery refuses this too") "names that differ in more than letter case"
    -- the analyzer could not take the name into its catalog for the statements that follow
    if Analyzer.ownNames.any (sameName · name) then
      notCovered "CREATE TEMP FUNCTION" ("the name " ++ name ++ ", which the SQL analyzer has as a function of its own, so that it cannot take yours; BigQuery itself refuses the names of its own built-in functions") "a name that the analyzer does not have"
  -- A function read before may call the one that is replaced; its body was put together with the old one.
  if lasting && (s.functions ++ s.callable).any (sameName · name) then
    notCovered "CREATE FUNCTION" ("a second definition of " ++ name) "one definition of every function that stays"
  -- the statement is what a contract states; no body of an aggregate is read here
  if aggregate = some true || !parts.isEmpty then
    if !lasting then notCovered "CREATE FUNCTION" ("the temporary aggregate function " ++ name) "the aggregation in the query itself, or a function named project.dataset.name with an external contract"
    return ([], { s with functions := name :: s.functions, funs := s.funs.filter (fun g => !sameName g.name name),
                         notes := s.notes ++ [unreadNote name "an aggregate function"] })
  if let some t := template? name language names signature.msg (if stated = some true then some type else none) code (body.map (·.msg)) then
    return ([], { s with functions := name :: s.functions, funs := s.funs.filter (fun g => !sameName g.name name),
                         templates := t :: s.templates.filter (fun g => !sameName g.name name) })
  if let (true, some why) := (lasting, opaqueFunction? language names code signature.msg body) then
    return ([], { s with functions := name :: s.functions, funs := s.funs.filter (fun g => !sameName g.name name),
                         notes := s.notes ++ [unreadNote name why.1] })
  if isJavaScript language && (code.bind (codeKey? names options)).isNone then
    notCovered "CREATE TEMP FUNCTION" ("the options of the function " ++ name ++ ", its code, or the name of a parameter, in this form") "OPTIONS with library, as a constant text or array of texts, and description only, a code that begins neither with the word library nor with the word parameter, and names without a line break"
  if isJavaScript language then
    let callee := tempCallee s.target name ((code.bind (codeKey? names options)).getD "")
    refuse (.code callee.fn callee.variant (Template.scalarText callee.fn callee.variant ".scalar" [] (((parameterTypes? signature.msg).map (·.map Ty.sql?)).getD (names.map fun _ => none)) type.sql?))
  if language ≠ "SQL" then
    notCovered "CREATE FUNCTION" ("a temporary function in the language " ++ language) "SQL, or JavaScript with an external contract; what other code does can be declared for a function project.dataset.name only"
  let types ← mapV (fun
    | .msg a => match a.get? "kind", oneMsg a "type" with
      | some [.enum "ARG_KIND_EXPR_FIXED"], some t => ty.parse t
      | _, _ => let why := (code.bind (unexpanded? names)).getD ("a body that is not in the answer", "a body in SQL")
        notCovered "CREATE FUNCTION" ("a parameter of " ++ name ++ " without a type, and " ++ why.1) ("parameters with a type, or " ++ why.2)
    | _ => refuse (.inconsistent "FunctionSignatureProto" "an argument that is no message")) ((signature.msg.get? "argument").getD [])
  if types.length ≠ names.length then refuse (.inconsistent "ResolvedCreateFunctionStmtProto" "not one type for every parameter")
  match body with
  | none => notCovered "CREATE FUNCTION" ("no resolved body of " ++ name) "a body whose type is known"
  | some e =>
    if !queryFree e.msg then notCovered "CREATE FUNCTION" (((code.bind (unexpanded? names)).getD ("a query in the body that reads a table, or a variable of the script", "an expression of the parameters")).1 ++ " (the function " ++ name ++ ")") ((code.bind (unexpanded? names)).getD ("a query in the body that reads a table, or a variable of the script", "an expression of the parameters")).2
    else
      let made : ScopeFun := ⟨name, names.zip types, type, e.msg⟩
      if !made.fits then
        refuse (.inconsistent "ResolvedCreateFunctionStmtProto" "two parameters of one name, a body of another type than the result, or an argument that is no parameter")
      else .ok ([], { s with functions := name :: s.functions, funs := made :: s.funs.filter fun g => !sameName g.name name })

/-- 意味: 読み取りの結果 `m` が、あれば、文を何も残さず、見える関数がどれも `ScopeFun.fits` であること。 -/
def FunctionsFit (m : V (List Command × Scope)) : Prop := ∀ y, m = .ok y → y.1 = [] ∧ ∀ g ∈ y.2.funs, g.fits = true

/-- **A function that is not temporary is held to the same conditions as a temporary one.** Every replacement of a call goes through `inlineCall`, which takes
only functions of the scope.

題名: スクリプトから呼べる関数は、一時的なものも、ジョブの後に残るものも、どれも本体を呼び出しの所に置いてよい形である

変数:
* `s` — 文の前に見えるもの
* `f` — CREATE FUNCTION の写し
* `x` — 実行する文（空の並び）と、次の文の前に見えるもの -/
theorem functionOf_fits {s : Scope} {f : RawFunction} {x : List Command × Scope} (h : s.functionOf f = .ok x) (hs : ∀ g ∈ s.funs, g.fits = true) :
    x.1 = [] ∧ ∀ g ∈ x.2.funs, g.fits = true := by
  have hr : ∀ {α : Type} {r : ReadRefusal} {k : α → V (List Command × Scope)}, FunctionsFit ((refuse r : V α) >>= k) := fun _ h => by cases h
  have hb : ∀ {α : Type} {m : V α} {k : α → V (List Command × Scope)}, (∀ a, FunctionsFit (k a)) → FunctionsFit (m >>= k) := fun hk y hy => by
    obtain ⟨a, -, h2⟩ := bind_ok.1 hy
    exact hk a y h2
  have hi : ∀ {c : Prop} [Decidable c] {a b : V (List Command × Scope)}, (c → FunctionsFit a) → (¬c → FunctionsFit b) → FunctionsFit (if c then a else b) :=
    fun ha hb => by split <;> first | exact ha ‹_› | exact hb ‹_›
  have key : FunctionsFit (s.functionOf f) := by
    unfold Scope.functionOf notCovered
    dsimp only
    repeat' first
      | with_reducible refine hi (fun _ => ?_) fun _ => ?_
      | with_reducible exact hr
      | with_reducible refine hb fun _ => ?_
      | split
    all_goals
      intro y hy
      cases hy
    all_goals
      refine ⟨rfl, fun g hg => ?_⟩
      first
        | exact hs g (List.mem_filter.1 hg).1
        | (rcases List.mem_cons.1 hg with rfl | hg
           · simp_all
           · exact hs g (List.mem_filter.1 hg).1)
  exact key x h



/-- 意味: IF EXISTS と書いた文が、テーブル `name` を、`s` のもとで在るとは扱わないこと。消してあるか、前の実行のものかもしれない対象である。 -/
def Scope.lacks (s : Scope) (name : String) : Bool := (s.table? name).isNone && (name == s.target || (s.dropped ++ s.ended).contains name)

/-- 意味: GRANT と ALTER が書く対象の種類のうち、テーブルかビューであるもの。名前は、プロジェクトが作るものと比べられる。 -/
def tableKinds : List String := ["TABLE", "VIEW", "MATERIALIZED VIEW", "EXTERNAL TABLE"]

/-- 意味: LIKE に書かれた、元のテーブルの名前。LIKE が無ければ「なし」。 -/
def likeWritten : Option RawLike → Option String
  | some (some a, _, _) => some a
  | _ => none

/-- 意味: LIKE、COPY、CLONE の元として、CREATE TABLE の文に書かれたテーブルの名前。どれも無ければ「なし」。 -/
def RawTable.source? (c : RawTable) : Option String :=
  match c.2.1.1.or c.2.1.2 with
  | some (.table _ n _ _) => some n
  | some _ => none
  | none => likeWritten c.1.2.2.2.2.2.1

/-- The page of CREATE TABLE: "IF NOT EXISTS: If any table exists with the same name, the CREATE statement has no effect." So the columns, the partitioning and the query it writes are not compared
with those of the table. The query is not evaluated, but a table that it reads has to exist: where one was missing the statement was seen to fail although it had nothing to do
(research/googlesql-full/bigquery-d20). So the statement is not idle where a table that it reads is known to be missing or may be.

意味: CREATE TABLE の文 `c` が、必ず何もしないこと。CREATE VIEW と、ノード自身の名前のテーブルを作る文では、いつも偽である。問い合わせや写しのもとのテーブルに、在るとは言えないもの（`Scope.lacks`）があれば、偽とする。`IF NOT EXISTS` と書いてあり、作るのが一時テーブルでなく、その名前のテーブルを、ほかのノードが先に作り終えている（`Scope.stands`）。
スクリプトが同じ名前のものを作ったか消した後では、偽とする。 -/
def Scope.idle (s : Scope) (c : RawTable) : Bool :=
  c.mode == "CREATE_IF_NOT_EXISTS" && c.1.1.2.2.1 == "CREATE_DEFAULT_SCOPE" && s.stands.contains c.name && (s.table? c.name).isNone && !s.dropped.contains c.name && !s.ended.contains c.name &&
    (Analyzer.nameParts? c.name).isSome && !(c.source?.toList ++ (c.2.2.2.2.map (·.2.2.mentions)).getD []).any s.lacks && !c.view && c.name != s.target

/-- 意味: CREATE TABLE の文 `c` が、問い合わせか LIKE、COPY、CLONE で挙げるテーブルの、SQL に書く名前。 -/
def RawTable.named (c : RawTable) : List String := ((c.source?.toList ++ (c.2.2.2.2.map (·.2.2.mentions)).getD []).map Adapter.pastTable).eraseDups

theorem Scope.idle_mode {s : Scope} {c : RawTable} (h : s.idle c = true) : c.mode = "CREATE_IF_NOT_EXISTS" := by
  simp only [Scope.idle, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1

theorem Scope.idle_view {s : Scope} {c : RawTable} (h : s.idle c = true) : c.view = false := by
  simp only [Scope.idle, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

theorem Scope.idle_other {s : Scope} {c : RawTable} (h : s.idle c = true) : c.name ≠ s.target := by
  simp only [Scope.idle, Bool.and_eq_true, bne_iff_ne] at h
  exact h.2

theorem Scope.idle_replace {s : Scope} {c : RawTable} (h : c.mode = "CREATE_OR_REPLACE") : s.idle c = false := by
  cases e : s.idle c with
  | false => rfl
  | true => rw [Scope.idle_mode e] at h; exact absurd h (by decide)

/-- 意味: CREATE TABLE IF NOT EXISTS の文 `c` が、前までの実行が残した内容を読むテーブル（`Scope.opening`）を、無ければ作ること。CREATE VIEW と、ノード自身の名前のテーブルを作る文では、いつも偽である。 -/
def Scope.opens (s : Scope) (c : RawTable) : Bool :=
  c.mode == "CREATE_IF_NOT_EXISTS" && c.1.1.2.2.1 == "CREATE_DEFAULT_SCOPE" && s.opening.any (·.name == c.name) && !c.view && c.name != s.target

theorem Scope.opens_replace {s : Scope} {c : RawTable} (h : c.mode = "CREATE_OR_REPLACE") : s.opens c = false := by
  simp [Scope.opens, h]

theorem Scope.opens_mode {s : Scope} {c : RawTable} (h : s.opens c = true) : c.mode = "CREATE_IF_NOT_EXISTS" := by
  simp only [Scope.opens, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem Scope.opens_view {s : Scope} {c : RawTable} (h : s.opens c = true) : c.view = false := by
  simp only [Scope.opens, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

theorem Scope.opens_other {s : Scope} {c : RawTable} (h : s.opens c = true) : c.name ≠ s.target := by
  simp only [Scope.opens, Bool.and_eq_true, bne_iff_ne] at h
  exact h.2

/-- 意味: 前までの実行が残した内容を読むテーブル `name` を、最初の実行のために作る文についての、外で確認する前提の文。 -/
def openText (name : String) : String :=
  "On the table " ++ name ++ ": where it is missing, CREATE TABLE IF NOT EXISTS makes it here without rows, before anything reads it; where it is there, it changes nothing. " ++
    "Confirm that what the specification states of the contents that earlier runs left there also holds of a table without rows. " ++
    "Whether the tool then sends the statements for a missing or for an existing table depends on when it looks; the goals are about both."

/-- 意味: 文が、作るテーブルに、行か、ほかのテーブルの作り方を与えること（問い合わせ、LIKE、COPY、CLONE）。 -/
def RawTable.fills (c : RawTable) : Bool := c.2.2.2.2.isSome || c.copies

/-- 意味: 文 `c` を、最初の実行のためにテーブルを作る文として読めない理由と、代わりの書き方。`past` は、前までの実行が残した内容の名前。 -/
def Scope.openFault? (s : Scope) (c : RawTable) (past : String) : Option (String × String) :=
  if c.fills then some ("with a query, LIKE, COPY or CLONE", "the columns alone, so that the table has no rows")
  else if !c.1.2.1.isEmpty || c.1.2.2.2.1.isSome then some ("with OPTIONS or a key", "the columns, PARTITION BY and CLUSTER BY alone")
  else if s.within.isSome || s.undoing.isSome then some ("inside a transaction", "the statement before BEGIN TRANSACTION")
  else if (s.table? c.name).isSome || (s.dropped ++ s.ended).contains c.name then some ("after this node has written or dropped it", "the statement before all others")
  else if s.awaited.isSome || s.visits.any fun v => v.1 == past || v.1 == c.name then
    some ("after a statement that reads it: in a first run that statement fails", "the statement before the first one that reads the table")
  else none

/-- **The safeguard of a first run.** The table is made by a node that runs later; this one reads what earlier runs left in it, and first makes it where it is missing. Then the contents it reads
are no rows (`begun_script`), and that is what the pipeline says of them where the table is missing (`Adapter.emptyQuery`), so that no command stays. The columns have to be those that
are declared for these contents. A limit or a default value would hold for the rows that a later statement adds, so there may be none. The partitioning is remembered like that of a table
that is replaced, because the node that makes the table replaces this one.

意味: 前までの実行が残した内容を読むテーブルを、無ければ、行の無いテーブルとして作る文。何も残さず、分割とクラスタ化を、作り直すテーブルのもの（`Scope.replaced`）と同じく覚える。もう作ってあるなら、何もしない。 -/
def Scope.beginOf (s : Scope) (place : Option String) (c : RawTable) : V (List Command × Scope) :=
  let s1 : Scope := { s with notes := s.notes ++ (openText c.name :: describedNotes place c), kinds := s.kinds ++ [(c.name, "TABLE")] }
  match s.opening.find? (·.name == c.name) with
  | none => refuse (.inconsistent "script" "a table whose earlier contents are not declared")
  | some o =>
    if s.begun.contains c.name && !c.fills then .ok ([], s1)
    else match s.openFault? c o.past with
    | some (why, way) => notCovered "CREATE TABLE IF NOT EXISTS" ("of " ++ c.name ++ ", whose contents from earlier runs this node reads, " ++ why) way
    | none => match s.createOf c with
      | .error r => .error r
      | .ok (cs, after) => match cs, after.table? c.name with
        | [.empty n .keep false _], some t =>
          if n ≠ c.name then refuse (.inconsistent "script" "a table with another name")
          else if (t.cols.map fun x => (LetterCase.letterKey x.1, some x.2)) ≠ o.cols.map fun x => (LetterCase.letterKey x.1, x.2) then
            notCovered "CREATE TABLE IF NOT EXISTS" ("of " ++ c.name ++ " with other columns than those declared for " ++ o.past ++ ": " ++ columnsText t.cols)
              "the columns that the node which makes the table gives it, in the same order, and the same ones in the declaration"
          else if t.limits.any (· ≠ {}) || t.defaults.any (fun d => !(Default.none.keptBy d)) then
            notCovered "CREATE TABLE IF NOT EXISTS" ("of " ++ c.name ++ ", whose contents from earlier runs this node reads, with NOT NULL, a length, a precision or a default value") "columns with a name and a type alone"
          else if t.form.isNone then
            notCovered "CREATE TABLE IF NOT EXISTS" ("of " ++ c.name ++ " with a partitioning or clustering that can differ from run to run") "constants there"
          else .ok ([], { s1 with replaced := s.replaced ++ [(c.name, t.form)] })
        | _, _ => refuse (.inconsistent "script" "a table without a query that is made by another statement")

/-- 意味: 文 `c` が、宣言 `o` のテーブルを、無ければ、行の無いテーブルとして作るだけのもので、読む文より先にあり、作るテーブルが、宣言された列だけを持ち、分割とクラスタ化が `form` であること。`s` は、文の前に見えるもの。 -/
structure Scope.Makes (s : Scope) (c : RawTable) (o : Opening) (form : Option SplitForm) : Prop where
  declared : o ∈ s.opening ∧ o.name = c.name
  first : s.openFault? c o.past = none
  table : ∃ cols after t, s.createOf c = .ok ([.empty c.name .keep false cols], after) ∧ after.table? c.name = some t ∧ t.form = form ∧
    (t.cols.map fun x => (LetterCase.letterKey x.1, some x.2)) = (o.cols.map fun x => (LetterCase.letterKey x.1, x.2)) ∧ (∀ l ∈ t.limits, l = {}) ∧ ∀ d ∈ t.defaults, Default.none.keptBy d = true
  steady : form.isSome = true

/-- 補助定理: 最初の実行のためにテーブルを作る文は、実行する文を何も残さず、2 度目からは何も変えない。 -/
theorem Scope.beginOf_ok {s : Scope} {place : Option String} {c : RawTable} {r : List Command × Scope} (h : s.beginOf place c = .ok r) :
    r.1 = [] ∧ c.fills = false ∧ ∃ more, r.2 = { s with notes := s.notes ++ (openText c.name :: describedNotes place c), kinds := s.kinds ++ [(c.name, "TABLE")], replaced := s.replaced ++ more } ∧
      ((more = [] ∧ s.begun.contains c.name = true) ∨ ∃ o form, more = [(c.name, form)] ∧ s.Makes c o form) := by
  unfold Scope.beginOf at h
  dsimp only at h
  split at h
  · cases h
  rename_i o ho
  split at h
  · rename_i hb
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact ⟨rfl, hb.2, [], by simp, .inl ⟨rfl, hb.1⟩⟩
  split at h
  · exact absurd h (by simp [notCovered])
  rename_i hf
  split at h
  · cases h
  rename_i cs after hc
  split at h
  · rename_i n cols t ht
    split at h
    · exact absurd h (by simp [refuse])
    rename_i hn
    obtain rfl := Classical.not_not.1 hn
    split at h
    · exact absurd h (by simp [notCovered])
    rename_i h1
    split at h
    · exact absurd h (by simp [notCovered])
    rename_i h2
    split at h
    · exact absurd h (by simp [notCovered])
    rename_i h3
    cases h
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_exists, not_and, Classical.not_not, Bool.not_eq_false] at h2
    have hs : c.fills = false := by
      unfold Scope.openFault? at hf
      split at hf
      · cases hf
      · exact Bool.eq_false_iff.2 ‹_›
    exact ⟨rfl, hs, _, rfl, .inr ⟨o, _, rfl, ⟨List.mem_of_find?_eq_some ho, by simpa using List.find?_some ho⟩, hf, ⟨cols, after, t, hc, ht, rfl, Classical.not_not.1 h1, h2.1, h2.2⟩,
      by simpa [Option.isSome_iff_ne_none] using h3⟩⟩
  · exact absurd h (by simp [refuse])

/-- 意味: 必ず何もしない CREATE TABLE IF NOT EXISTS についての、外で確認する前提の文。`name` は、そのテーブル。`sources` は、文の中の問い合わせと LIKE、COPY、CLONE が挙げるテーブルで、文が何もしなくても、在ることが要る。 -/
def idleText (name : String) (sources : List String) : String :=
  "On the table " ++ name ++ ": CREATE TABLE IF NOT EXISTS does nothing here, because the node that makes this table, which this node waits for, has run before it; nothing takes the table away in between. A query that the statement holds is taken not to be evaluated." ++
    if sources.isEmpty then "" else " Every table that the statement names as a source (in its query, or after LIKE, COPY or CLONE) has to exist all the same, or the statement fails; confirm that each is there when the statement runs: " ++ ", ".intercalate sources ++ "."

/-- **A statement that changes neither rows nor columns** gives no command.

意味: 行も列も変えない、種類が `what` の文を、読み飛ばす。`kind` は、文に書かれた対象の種類。スクリプトが作ったテーブルを、ほかの種類として扱う文は断る。ノードのテーブルの種類は、
後で確かめる（`Translate.kindFault?`）。文が成功することについての前提 `notes` を、外で確かめることとして残す。無いと分かっているテーブルについての文は、必ず
失敗するので断る。`quiet` は、対象が無くてもよいこと（IF EXISTS）。 -/
def Scope.passOver (s : Scope) (what name : String) (notes : List String) (kind : String) (quiet : Bool) : V (List Command × Scope) :=
  if tableKinds.contains kind && !quiet && s.lacks name then
    notCovered what ("the table " ++ name ++ ", which does not exist here") "an object that exists"
  else if tableKinds.contains kind && (s.table? name).isNone && !s.lacks name && (Analyzer.nameParts? name).isNone then
    notCovered what ("the name " ++ name ++ ", which does not say the project and the dataset") "a name project.dataset.name, which can be compared with what the project makes"
  else if kind != "TABLE" && name != s.target && (s.table? name).isSome then
    notCovered what (kind ++ " " ++ name ++ ", which is a table") "a statement for the kind of object that the name stands for"
  else .ok ([], { s with notes := s.notes ++ notes, kinds := s.kinds ++ [(name, kind)] })

/-- **A statement that is passed over gives no command, and is noted.**

題名: 読み飛ばした文は、実行する文を何も残さず、その文についての前提が、外部で確認することに加わる

変数:
* `s` — その文までに分かっていること
* `what` — 文の種類。例: `GRANT`
* `name` — 対象
* `notes` — その文についての前提
* `kind` — 文に書かれた、対象の種類。例: `TABLE`
* `quiet` — 対象が無くてもよいこと
* `cs` — 残る文
* `s'` — その文の後に分かっていること -/
theorem passOver_noted {s s' : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} {cs : List Command}
    (h : s.passOver what name notes kind quiet = .ok (cs, s')) :
    cs = [] ∧ s'.notes = s.notes ++ notes := by
  unfold Scope.passOver at h
  repeat' first
    | (cases h; exact ⟨rfl, rfl⟩)
    | (cases h; done)
    | split at h

/-! ## ALTER TABLE on columns -/

/-- 意味: ALTER の後の列の値が、前の行のどこから来るか。`kept` は前の `i` 番目の列、`cast` はその列を新しい型に変えたもの、`fresh` は
新しい列で、NULL（配列の列では、書き込むと空の配列）。 -/
inductive ValueSource where
  | kept (i : Nat)
  | cast (i : Nat)
  | fresh
  deriving DecidableEq

/-- 意味: ALTER の途中か後の、列 1 つ。`initial` は既定の値。 -/
structure AlteredColumn where
  name : String
  type : Ty
  limit : Limit
  initial : Default
  source : ValueSource

/-- 意味: ALTER の前の列。 -/
def ScopeTable.altered (t : ScopeTable) : List AlteredColumn :=
  t.cols.zipIdx.map fun (c, i) => ⟨c.1, c.2, (t.limits[i]?).getD {}, t.initial i, .kept i⟩

/-- 意味: 名前が `n` の列だけを `f` で変える。名前は、大文字と小文字を区別しない。無ければ、`quiet`（IF EXISTS）なら何もせず、そうでなければ
断る。A から Z のほかの文字の大文字と小文字だけが違う列があれば、同じ列かどうかを公式文書は述べないので、断る。 -/
def onColumn (quiet : Option Bool) (n : String) (cs : List AlteredColumn) (f : AlteredColumn → V AlteredColumn) : V (List AlteredColumn) :=
  if cs.any fun c => sameColumn c.name n && !sameName c.name n then
    notCovered "ALTER TABLE" ("the column " ++ n ++ ", which differs from a column of the table in the case of letters other than A to Z") "the name as the table has it"
  else if cs.any fun c => sameName c.name n then mapV (fun c => if sameName c.name n then f c else .ok c) cs
  else if quiet.getD false then .ok cs
  else notCovered "ALTER TABLE" ("the column " ++ n ++ ", which the table does not have") "a column of the table"

/-- 意味: 公式文書が `ALTER COLUMN SET DATA TYPE` に認める、別の型への変更。 -/
def widening : List (Core.SqlType × Core.SqlType) :=
  [(.int64, .numeric), (.int64, .bignumeric), (.int64, .float64), (.numeric, .bignumeric), (.numeric, .float64)]

/-- 意味: 列の型を変える。同じ型なら、長さを長くするか、外すことだけ。違う型なら、`widening` にあるものだけ。既定の値がどうなるかを公式文書は
述べないので、あれば「分からない」にする。 -/
def AlteredColumn.retyped (c : AlteredColumn) (t : Ty) (length : Option Nat) : V AlteredColumn :=
  let initial : Default := match c.initial with
    | .none => .none
    | _ => .unknown "the type of the column was changed"
  let longer : Bool := match c.limit.length, length with
    | _, none => true
    | some a, some b => decide (a ≤ b)
    | none, some _ => false
  if c.type == t then
    if longer then .ok { c with limit := { c.limit with length := length }, initial := initial }
    else notCovered "ALTER COLUMN SET DATA TYPE" ("a shorter length of " ++ c.name) "a longer one, or none"
  else match c.type.sql?, t.sql?, c.source with
    | some a, some b, .kept i =>
      if widening.contains (a, b) then .ok { c with type := t, initial := initial, source := .cast i }
      else notCovered "ALTER COLUMN SET DATA TYPE" (c.type.show ++ " to " ++ t.show) "INT64 to NUMERIC, BIGNUMERIC or FLOAT64, and NUMERIC to BIGNUMERIC or FLOAT64"
    | _, _, _ => notCovered "ALTER COLUMN SET DATA TYPE" ("a second change of " ++ c.name ++ ", or a type without a meaning") "one change of the type in a statement"

/-- **One action of an ALTER TABLE**, on the columns and on the names that the statement has dropped. An action BigQuery certainly
refuses is refused.

意味: ALTER TABLE の操作 1 つ。左は列、右は、同じ文がここまでに消した列の名前。`even` は、テーブルに書かれた
既定の丸め方。 -/
def alterStep (even : Option Bool) (x : List AlteredColumn × List String) : RawAction → V (List AlteredColumn × List String)
  | .options os => withReasons (alterReasons true os) (.ok x)
  | .columnOptions q n os => withReasons (columnOptionReasons os) ((onColumn q n x.1 .ok).map fun cs => (cs, x.2))
  | .add q (name, type, said, hidden, col, initial) =>
    if x.1.any fun c => sameName c.name name then
      if q.getD false then .ok x else notCovered "ADD COLUMN" ("the column " ++ name ++ ", which the table has") "a new name, or IF NOT EXISTS"
    else if x.1.any fun c => LetterCase.letterKey c.name = LetterCase.letterKey name then
      notCovered "ADD COLUMN" ("the column " ++ name ++ ", which differs from a column of the table only in the case of letters") "a name that differs in more"
    else if x.2.any fun d => LetterCase.letterKey d = LetterCase.letterKey name then notCovered "ADD COLUMN" ("the name " ++ name ++ " that the same statement dropped") "another name, or a statement of its own"
    else if initial.isSome then notCovered "ADD COLUMN" ("a default value of " ++ name) "ADD COLUMN without one, and then ALTER COLUMN SET DEFAULT"
    else if said.any fun a => a.1.getD false then notCovered "ADD COLUMN" ("NOT NULL for " ++ name) "a column that accepts NULL"
    else if (col.name, col.type) ≠ (name, type) then refuse (.inconsistent "ResolvedColumnDefinitionProto" "a column with two names or types")
    else withReasons (columnReasons (name, type, said, hidden, col, initial))
      ((columnLimit even (name, type, said, hidden, col, initial)).map fun l => (x.1 ++ [⟨name, type, l, .none, .fresh⟩], x.2))
  | .drop q n =>
    (onColumn q n x.1 .ok).map fun cs => (cs.filter fun c => !sameName c.name n, if cs.any fun c => sameName c.name n then n :: x.2 else x.2)
  | .rename q n m =>
    if LetterCase.letterKey n = LetterCase.letterKey m then notCovered "RENAME COLUMN" (n ++ " to " ++ m) "a name that differs in more than letter case"
    else if (x.1.any fun c => sameName c.name n) && x.1.any fun c => LetterCase.letterKey c.name = LetterCase.letterKey m then
      notCovered "RENAME COLUMN" (n ++ " to " ++ m ++ ", which the table has") "a name that is free"
    else (onColumn q n x.1 fun c => .ok { c with name := m }).map fun cs => (cs, x.2)
  | .retype q n t p said =>
    if said.any fun a => a.1.getD false then notCovered "ALTER COLUMN SET DATA TYPE" "NOT NULL" "a type"
    else if said.any fun a => a.2.isSome && a.2.getD (none, none) != p.getD (none, none) then refuse (.inconsistent "ResolvedAlterColumnSetDataTypeActionProto" "two different lengths")
    else do
      let l ← columnLimit none (n, t, some (none, [], [], p), none, ⟨0, "", n, t⟩, none)
      let cs ← onColumn q n x.1 fun c =>
        if c.limit.inside.isSome then notCovered "ALTER COLUMN SET DATA TYPE" ("a limit inside " ++ c.name) "a column without a limit at an element or a field"
        else if l.digits.isSome || c.limit.digits.isSome then notCovered "ALTER COLUMN SET DATA TYPE" ("a precision of " ++ c.name) "a type without a precision, before and after"
        else c.retyped t l.length
      .ok (cs, x.2)
  | .dropRequired q n =>
    (onColumn q n x.1 fun c =>
      if c.limit.required then .ok { c with limit := { c.limit with required := false } }
      else notCovered "ALTER COLUMN DROP NOT NULL" ("the column " ++ n ++ ", which accepts NULL already") "a column with NOT NULL").map fun cs => (cs, x.2)
  | .setDefault q n d => (onColumn q n x.1 fun c => .ok { c with initial := d.2 }).map fun cs => (cs, x.2)
  | .addKey .. | .dropKey .. => notCovered "ALTER TABLE" "a key beside a change of a column" "a statement of its own for each"
  | .dropDefault q n =>
    (onColumn q n x.1 fun c => match c.initial with
      | .none => notCovered "ALTER COLUMN DROP DEFAULT" ("the column " ++ n ++ ", which has no default value") "a column with one"
      | _ => .ok { c with initial := .none }).map fun cs => (cs, x.2)

/-- 意味: `i` 番目の列を、テーブルを読む走査の列としたもの。 -/
def ScopeTable.col (t : ScopeTable) (i : Nat) : Col :=
  ⟨i + 1, t.name, ((t.cols[i]?).map (·.1)).getD "", ((t.cols[i]?).map (·.2)).getD (.simple "INT64")⟩

/-- 意味: テーブルのすべての列を読む走査。 -/
def ScopeTable.scan (t : ScopeTable) : Scan :=
  .table ⟨(List.range t.cols.length).map t.col, false, []⟩ t.name "" (List.range t.cols.length)

/-- 意味: ALTER の後の列の値の式。前の行の上で計算する。 -/
def AlteredColumn.value (t : ScopeTable) (c : AlteredColumn) : Expr := match c.source with
  | .kept i => .col (t.col i) false
  | .cast i => .cast c.type (.col (t.col i) false) false
  | .fresh => nullOf c.type

/-- 意味: ALTER の後の列と、その値の式。 -/
def ScopeTable.parts (t : ScopeTable) (cs : List AlteredColumn) : List (Col × Expr) :=
  cs.zipIdx.map fun (c, k) => (⟨t.cols.length + 1 + k, t.name, c.name, c.type⟩, c.value t)

/-- **The new content of a table as a query on the present one.**

意味: ALTER の後のテーブルの内容を、前の内容から作る問い合わせ。前の行ごとに、ちょうど 1 行。 -/
def ScopeTable.remake (t : ScopeTable) (cs : List AlteredColumn) : Stmt :=
  ⟨(t.parts cs).map fun x => (x.1.name, x.1), .project (Build.hd ((t.parts cs).map (·.1))) (t.parts cs) t.scan, false⟩

/-- 意味: 操作が、列の名前を変えるものであること。 -/
def RawAction.isRename : RawAction → Bool
  | .rename .. => true
  | _ => false

/-- 意味: 操作が、テーブルの列を足すか、消すか、名前か型を変えること。 -/
def RawAction.reshapes : RawAction → Bool
  | .add .. | .drop .. | .rename .. | .retype .. => true
  | _ => false

/-- 意味: 操作が、列の設定、NOT NULL、既定の値だけを変えること。 -/
def RawAction.annotates : RawAction → Bool
  | .columnOptions .. | .dropRequired .. | .setDefault .. | .dropDefault .. => true
  | _ => false

/-- 意味: 操作が、主キーか外部キーの宣言を加えるか消すこと。 -/
def RawAction.keys : RawAction → Bool
  | .addKey .. | .dropKey .. => true
  | _ => false

/-- 意味: 列の並び、名前、型か、キーの宣言を変える操作であること。BigQuery は、`ALTER TABLE IF EXISTS` にこの操作を書いた文を拒む。 -/
def RawAction.adjusts (a : RawAction) : Bool := a.reshapes || a.keys

/-- 意味: `ALTER TABLE IF EXISTS` に `RawAction.adjusts` の操作を書いた文を断る理由と、代わりの書き方。 -/
def quietly : String × String :=
  ("IF EXISTS of the table with a change of its columns, their names or types, or its keys, which BigQuery refuses in every run",
    "ALTER TABLE without IF EXISTS (of a column or a key, IF EXISTS and IF NOT EXISTS can be written)")

/-- 意味: 操作が、既定の値を決めるか消すこと。 -/
def RawAction.givesDefault : RawAction → Bool
  | .setDefault .. | .dropDefault .. => true
  | _ => false

/-- 意味: 列への操作の種類と、列の名前。既定の値を決める操作と消す操作は、同じ種類とする。名前は、大文字と小文字を区別しない形にする。列への操作でなければ「なし」。 -/
def RawAction.onColumn? (a : RawAction) : Option (String × List Char) :=
  (match a with
    | .options _ | .addKey .. | .dropKey .. => none
    | .add _ c => some c.1
    | .columnOptions _ n _ | .drop _ n | .rename _ n _ | .retype _ n .. | .dropRequired _ n | .setDefault _ n _ | .dropDefault _ n => some n).map fun n =>
      (if a.givesDefault then "a default value" else if columnActionTag a = "" then actionTag a else columnActionTag a, LetterCase.letterKey n)

/-- 意味: 操作が、列を足すものであること。 -/
def RawAction.isAdd : RawAction → Bool
  | .add .. => true
  | _ => false

/-- 意味: 操作が、列を消すものであること。 -/
def RawAction.isDrop : RawAction → Bool
  | .drop .. => true
  | _ => false

/-- The documents repeat ADD COLUMN, DROP COLUMN and RENAME COLUMN in one statement and let RENAME COLUMN stand beside no other action. They show no statement with ADD, DROP and SET DATA TYPE beside
each other and none with two SET DATA TYPE, so whether it succeeds is not known, and it is refused. BigQuery refuses at every
run a statement with an action of `RawAction.reshapes` and one of `RawAction.annotates` ("does not support mixing"), and one with two SET OPTIONS of the table ("supports only one
SET OPTIONS action"), and one with an action on a key and SET OPTIONS (all observed 2026-12-26). Several actions on keys are accepted (documented for ADD, observed for DROP with ADD).
SET OPTIONS of the table or an action on a key beside an action on a column is refused too, and so are two SET DEFAULT for one column ("only one ... for each column"; observed 2026-12-26).
That the same holds for every other action given twice for one column is not observed; it is refused here.

意味: 1 つの ALTER に並べてよい操作であること。1 つだけか、すべてが RENAME COLUMN か、すべてが列を足すものか、すべてが列を消すものか、すべてが列の設定、NOT NULL、既定の値だけを変えるものか、すべてがキーの宣言を加えるか消すもの。同じ列への同じ操作は、2 度書けない。 -/
def combined (actions : List RawAction) : Bool :=
  decide (actions.filterMap (·.onColumn?)).Nodup && (decide (actions.length ≤ 1) || actions.all (·.isRename) || actions.all (·.isAdd) || actions.all (·.isDrop) || actions.all (·.annotates) || actions.all (·.keys))

/-- 意味: 並べてよくない操作を並べた ALTER について、断るときに言うことと、代わりの書き方。 -/
def uncombined : String × String :=
  ("actions that BigQuery does not accept in one statement, or of which that is not known",
    "one action, or only RENAME COLUMN, or only ADD COLUMN, or only DROP COLUMN, or only ALTER COLUMN with SET OPTIONS, DROP NOT NULL, SET DEFAULT and DROP DEFAULT, or only ADD and DROP of keys and constraints, and none of them twice for one column; the others in a statement of their own")

/-- 意味: 設定だけを変える操作なら、その設定。 -/
def RawAction.only? : RawAction → Option (List RawOption)
  | .options os => some os
  | .columnOptions _ _ os => some os
  | .addKey .. | .dropKey .. => some []
  | _ => none

/-- 意味: 主キーか外部キーの宣言を加えるか消す操作を書いたもの。ほかの操作では「なし」。 -/
def RawAction.keyText (all : Bool) : RawAction → Option String
  | .addKey _ (.primary _ _ _ _ cs) _ => some ("ADD PRIMARY KEY (" ++ ", ".intercalate (cs.map (clipped all 120)) ++ ") NOT ENFORCED")
  | .addKey q (.foreign n _ t _ _ _ _ cs) _ =>
    some ("ADD " ++ ((n.filter (· != "")).map fun n => "CONSTRAINT " ++ (if q.getD false then "IF NOT EXISTS " else "") ++ clipped all 120 n ++ " ").getD "" ++ "FOREIGN KEY (" ++ ", ".intercalate (cs.map (clipped all 120)) ++
      ") REFERENCES " ++ (t.2.2.or t.1).getD "another table" ++ " NOT ENFORCED")
  | .dropKey q none => some ("DROP PRIMARY KEY" ++ if q.getD false then " IF EXISTS" else "")
  | .dropKey q (some n) => some ("DROP CONSTRAINT " ++ (if q.getD false then "IF EXISTS " else "") ++ clipped all 120 n)
  | _ => none

/-- 意味: 列を変える操作 1 つを、列の名前とともに書いたもの。設定だけを変える操作では「なし」。 -/
def RawAction.columnText (all : Bool) : RawAction → Option String
  | .options _ | .columnOptions .. | .addKey .. | .dropKey .. => none
  | .add _ c =>
    let os := (c.2.2.1.map (·.2.1)).getD []
    let inner := (innerOptions shapeDepth c.1 c.2.1 ((c.2.2.1.map (·.2.2.1)).getD [])).filter (!·.2.isEmpty)
    some (("ADD COLUMN " ++ clipped all 120 c.1 ++ " " ++ unsaid all ++ if os.isEmpty then "" else " " ++ optionsText all os) ++
      String.join (inner.map fun x => ", " ++ clipped all 120 x.1 ++ " " ++ optionsText all x.2))
  | .drop _ n => some ("DROP COLUMN " ++ clipped all 120 n)
  | .rename _ n m => some ("RENAME COLUMN " ++ clipped all 120 n ++ " TO " ++ clipped all 120 m)
  | .retype _ n .. => some ("ALTER COLUMN " ++ clipped all 120 n ++ " SET DATA TYPE " ++ unsaid all)
  | .dropRequired _ n => some ("ALTER COLUMN " ++ clipped all 120 n ++ " DROP NOT NULL")
  | .setDefault _ n _ => some ("ALTER COLUMN " ++ clipped all 120 n ++ " SET DEFAULT " ++ unsaid all)
  | .dropDefault _ n => some ("ALTER COLUMN " ++ clipped all 120 n ++ " DROP DEFAULT")

/-- 意味: 操作 `a` が付ける設定のうち `keep` のものを書いたもの。無ければ「なし」。 -/
def RawAction.optionText (all : Bool) (keep : RawOption → Bool) (a : RawAction) : Option String :=
  let os := (a.only?.getD []).filter keep
  if os.isEmpty then none else some (match a with
    | .columnOptions _ n _ => "ALTER COLUMN " ++ clipped all 120 n ++ " SET " ++ optionsText all os
    | _ => "SET " ++ optionsText all os)

/-- 意味: 列を変える ALTER TABLE が言うこと。 -/
def alterText (place : Option String) (actions : List RawAction) : String :=
  shortly place fun all => "ALTER TABLE " ++ briefly all (actions.filterMap (·.columnText all))

/-- 意味: 列の名前も型も値も変えない ALTER TABLE についての前提の文。 -/
def limitsNote (place : Option String) (name : String) (actions : List RawAction) : String := passedNote (alterText place actions) name alterEffect

/-- 意味: 文を何も残さない、列を変える ALTER TABLE についての前提の文。対象が、文の前の `s` に無ければ、この実行が残すものを変えないことを述べる。 -/
def Scope.idleNote (s : Scope) (place : Option String) (name : String) (actions : List RawAction) : String :=
  if (s.table? name).isNone then absentNote (alterText place actions) name else limitsNote place name actions

/-- **A declared key proves nothing.** BigQuery does not enforce it and may rely on it when it plans a query, so the data have to satisfy it. That the rows satisfy it is
checked in the model (`Scope.keyChecks`).

意味: 外部キーの宣言を IF NOT EXISTS で加える文についての、前から在るキーについての前提の文。ほかの操作には、無い。 -/
def constraintNotes (name : String) (actions : List RawAction) : List String :=
  actions.filterMap fun
      | .addKey (some true) (.foreign (some n) ..) _ => some ("ADD CONSTRAINT IF NOT EXISTS on " ++ name ++ " leaves a key with the name " ++ n ++ " that is there already as it is, also where its columns or the table it refers to are others than those written now. Confirm outside that such an older key, if there is one, is the one written.")
      | _ => none

/-- The documentation: setting a value to NULL clears the value of that option.

意味: 種類が `kind`、対象が `name` の ALTER が付ける設定についての前提の文。分割の期限を付けること、それを NULL で無くすこと、変更の履歴には、それぞれの文がある。
`gone` は、IF EXISTS と書かれ、対象を在るものとして扱わないこと。 -/
def optionNotes (gone : Bool) (place : Option String) (kind name : String) (actions : List RawAction) : List String :=
  let fading (all : Bool) := actions.filterMap (·.optionText all fun o => expiresPartitions o && !o.2.2.1.isNull)
  let cleared (all : Bool) := actions.filterMap (·.optionText all fun o => expiresPartitions o && o.2.2.1.isNull)
  let others (all : Bool) := actions.filterMap fun a => (a.keyText all).or (a.optionText all fun o => !expiresPartitions o)
  if gone then [absentNote (shortly place fun all => kind ++ " " ++ briefly all (actions.filterMap fun a => (a.keyText all).or (a.optionText all fun _ => true))) name] else
  (if (others false).isEmpty && !((fading false).isEmpty && (cleared false).isEmpty) then [] else
    [passedNote (shortly place fun all => kind ++ " " ++ if (others all).isEmpty then "SET OPTIONS ()" else briefly all (others all)) name optionEffect]) ++
    (if (fading false).isEmpty then [] else [fadeNote (shortly place fun all => kind ++ " " ++ briefly all (fading all)) name]) ++
    (if (cleared false).isEmpty then [] else [passedNote (shortly place fun all => kind ++ " " ++ briefly all (cleared all)) name clearEffect]) ++ (historyNotes name (actions.flatMap (·.only?.getD [])) ++ constraintNotes name actions)

/-- The pages of DROP COLUMN and RENAME COLUMN exclude the columns a table is partitioned or clustered by. SET DATA TYPE is refused for a partitioning column and accepted for a
clustering column (observed 2026-12-26).

意味: 分割とクラスタ化の式 `w` のどれかに、列 `n` が使われていて、その列を変えられないこと。`converts` が真なら、別の型にするだけなので、分割の式だけを見る。 -/
def usedIn (w : List Kept × List Kept) (n : String) (converts : Bool) : Bool := (if converts then w.1 else w.1 ++ w.2).any fun k => (namesIn k.msg).any (sameName · n)

/-- 意味: 操作が、テーブル `t` の列を消すか、名前を変えるか、別の型にするとき、その列と、別の型にするだけであること。ほかの操作では「なし」。 -/
def ScopeTable.touches (t : ScopeTable) (a : RawAction) : Option (String × Bool) :=
  match a with
  | .drop _ n | .rename _ n _ => some (n, false)
  | .retype _ n ty _ _ => if t.cols.any (fun c => sameName c.1 n && c.2 == ty) then none else some (n, true)
  | _ => none

/-- 意味: 操作が消すか、名前を変えるか、別の型にする列で、テーブル `t` の分割かクラスタ化に使われていて、変えられないと分かるもの。無ければ「なし」。分割とクラスタ化の一方だけが分かるときは、それを調べる。 -/
def ScopeTable.holds (t : ScopeTable) (a : RawAction) : Option String := ((t.touches a).filter fun x => usedIn t.laid.1 x.1 x.2).map (·.1)

/-- 意味: テーブル `t` が、分割かクラスタ化をスクリプトの外のテーブルから引き継いでいて、操作 `actions` が列を消すか、名前を変えるか、別の型にするとき、すべてのノードを読んだ後に確かめるもの
（`Translate.Done.handsOn`）。丸め方は、作る文のところで確かめるので、ここでは問わない。 -/
def ScopeTable.borrowed (t : ScopeTable) (actions : List RawAction) : List Taken :=
  match t.laid.2, actions.filterMap t.touches with
  | some source, n :: ns => [(source, (true, none), (n :: ns).map fun x => .free x.1 x.2)]
  | _, _ => []

/-- 意味: 分割かクラスタ化に使われた列を、操作が消さず、名前も型も変えないことの検査。 -/
def ScopeTable.keepsSplit (t : ScopeTable) (actions : List RawAction) : V Unit :=
  match actions.findSome? t.holds with
  | some n => notCovered "ALTER TABLE" ("drops, renames or converts the column " ++ n ++ ", by which the table is partitioned or clustered") "a column by which the table is neither partitioned nor clustered, or a new table"
  | none => .ok ()

/-- 意味: 列を消すか、名前か型を変える操作なら、その列。 -/
def RawAction.moved? : RawAction → Option String
  | .drop _ n | .rename _ n _ | .retype _ n .. => some n
  | _ => none

/-- **A column of a key stays as it is.** BigQuery refuses to drop, rename or convert it (observed 2026-12-26 for a primary key).

意味: 列を変える操作 1 つの後で、テーブル `name` のキーについて分かっていること。在ると分かっているキーの列を変えるなら断る。前の実行のキーが残っているかもしれなければ、変えた列を記録し、スクリプトが残すキーと、すべての文を読んだ後に比べる（`touchedKey?`）。 -/
def keptKeys (name : String) (ks : List (String × KeyFact)) (a : RawAction) : V (List (String × KeyFact)) :=
  match a.moved? with
  | none => .ok ks
  | some n =>
    if ((keyedBy name [] ks).any fun k => k.2.any (sameColumn n)) || referredTo name n ks then
      notCovered "ALTER TABLE" ("drops, renames or converts the column " ++ n ++ " of a key of " ++ name ++ ", or one that a foreign key refers to") "a column of no key, or DROP PRIMARY KEY or DROP CONSTRAINT before"
    else .ok (if knowsKeys name ks then ks else (name, .touched n (absentKeys name ks)) :: ks)

/-- 意味: スクリプト `scopes` のどれかが、前の実行のキーが残っているかもしれないときに変えた列（テーブルと列）で、どれかのスクリプトが残すキーの列であるもの。次の実行では、そのキーが在るので、文が失敗する。 -/
def touchedKey? (scopes : List Scope) : Option (String × String) :=
  scopes.findSome? fun s => s.keys.findSome? fun
    | (t, .touched c absent) => if scopes.any fun s' => (keyedBy t [] s'.keys).any fun k => !absent.contains k.1 && k.2.any (sameColumn c) then some (t, c) else none
    | _ => none

/-- 意味: BigQuery が受け付けるかどうかを、列のいまの長さか NOT NULL が決める操作であること。型か長さの変更（長さは、短くも、新しく付けることもできない）と、NOT NULL を外すこと。 -/
def RawAction.asksLimits : RawAction → Bool
  | .retype .. | .dropRequired .. => true
  | _ => false

/-- 意味: 列を変える文の操作 `actions` のどれかが、列のいまの制限によって失敗しうるとき、その制限の元が、前から在る対象 `target` のテーブルなら、その制限について、外で確かめること。
対象そのものを変えるときも、対象を LIKE、COPY、CLONE の元にして作ったテーブルや、その写しを変えるときも同じである。書いてよいほかの前からあるテーブルの制限は、宣言のとおりであることを、`ScopeTable.thereNotes` が求める。 -/
def ScopeTable.exactNotes (t : ScopeTable) (target : String) (actions : List RawAction) : List String :=
  if actions.any (·.asksLimits) then t.drawn.toList.map (exactNote target) else []

/-- **ALTER TABLE on the columns of a known table.** One statement can combine only what `combined` lists.
IF EXISTS on a table that is not known to exist gives no command: a later statement cannot read or change that table before it is made
again, because it is not in `tables`.

意味: 列を変える ALTER TABLE。操作を書かれた順に、分かっている列に当てはめる。列か値が変わるなら、テーブルを、いまの内容から作った内容で
置き換える文 1 つにする。NOT NULL や既定の値だけが変わるなら、文は無い。無いテーブルについての IF EXISTS は、何もしない。 -/
def Scope.alterOf (s : Scope) (place : Option String) (name : String) (quiet : Bool) (actions : List RawAction) : V (List Command × Scope) :=
  match s.table? name with
  | none =>
    if quiet && combined actions && (name == s.target || s.dropped.contains name) then .ok ([], { s with notes := s.notes ++ [s.idleNote place name actions], kinds := s.kinds ++ [(name, "TABLE")] })
    else notCovered "ALTER TABLE" ("changes the columns of " ++ name) "the table of the pipeline, when it exists, or a table made before in the script"
  | some t => do
    let keys ← (t.keepsSplit actions).bind fun _ => actions.foldlM (keptKeys name) s.keys
    if !combined actions then notCovered "ALTER TABLE" uncombined.1 uncombined.2
    let (cs, _) ← actions.foldlM (alterStep t.even) (t.altered, [])
    if cs.isEmpty then notCovered "ALTER TABLE" ("every column of " ++ name ++ " is dropped") "a table with a column"
    let after : ScopeTable := { t with cols := cs.map fun c => (c.name, c.type), limits := cs.map (·.limit), defaults := cs.map (·.initial) }
    let same : Bool := decide (after.cols = t.cols) && decide (cs.map (·.source) = (List.range t.cols.length).map ValueSource.kept)
    let cast := cs.any fun c => match c.source with
      | .cast _ => true
      | _ => false
    let temp := name != s.target && (Analyzer.nameParts? name).isNone
    .ok (if same then [] else [.create name .replace temp (t.remake cs)], { s.withTable after with
      keys := keys
      assumed := s.assumed ++ t.borrowed actions
      kinds := s.kinds ++ [(name, "TABLE")]
      notes := s.notes ++ (if same then s.idleNote place name actions else alterNote (alterText place actions) name cast t.split.isSome) :: (roundingNotes name ((cs.filter fun c => decide (c.source = .fresh)).map fun c => (c.name, c.limit)) ++ t.exactNotes s.target actions) })

/-- 意味: 操作が列に付ける設定を断る理由。列の設定を変えない操作には無い。 -/
def RawAction.columnReasons : RawAction → List ReadRefusal
  | .columnOptions _ _ os => columnOptionReasons os
  | _ => []

/-- 意味: 設定を付ける列が、分かっているテーブル `t` に在ることの検査。 -/
def ScopeTable.hasColumnOf (t : ScopeTable) : RawAction → V Unit
  | .columnOptions q n _ => (onColumn q n t.altered .ok).map fun _ => ()
  | _ => .ok ()

/-- 意味: 見えているテーブル `name` の、分割とクラスタ化のうち分かっているもの。見えなければ、どちらも無いとする。 -/
def Scope.laidOf (s : Scope) (name : String) : SplitForm := ((s.table? name).map (·.laid)).getD (([], []), none)

/-- 意味: 宣言されたキーが、文の成功のほかに何も問わない形であること。強制しないと書かれ、設定も、照合や更新についての指定も無い。 -/
def RawKey.plain : RawKey → Bool
  | .primary _ os u n _ => os.isEmpty && u.getD false && n.all (· == "")
  | .foreign _ _ _ _ (m, u, d) e os _ => os.isEmpty && !e.getD true && m.all (· == "SIMPLE") && u.all (· == "NO_ACTION") && d.all (· == "NO_ACTION")

/-- 意味: キーの列の名前。書かれた順。 -/
def RawKey.columns : RawKey → List String
  | .primary _ _ _ _ cs | .foreign _ _ _ _ _ _ _ cs => cs

/-- **A key can be declared once.** On a table that stays from run to run a statement that declares it without looking succeeds in one run and fails in the next.

意味: 操作 1 つが、列が `cols` のテーブル `name` のキーについて分かっていること `ks` を、どう変えるか。在ると分かっているか、前の実行が残したかもしれないキーを、IF NOT EXISTS と書かずに加える文と、無いかもしれないキーを、IF EXISTS と書かずに消す文は断る。
キーにできない列（`keyColumnFault?`）と、外部キーが指せない列（`referenceFault?`）も断る。`known` は、文から見えるテーブルの列。見えないテーブルを指す外部キーは、すべてのノードを読んだ後に確かめる（`KeyFact.refers`）。 -/
def keyStep (name : String) (cols : List (String × Option Core.SqlType)) (known : String → Option (List (String × Option Core.SqlType))) (ks : List (String × KeyFact)) :
    RawAction → V (List (String × KeyFact))
  | .addKey q k _ =>
    if !k.plain then notCovered "ALTER TABLE" "a key that is enforced, or has a name (a primary key), options, or a rule for matching, updates or deletes" "a key with NOT ENFORCED and nothing else"
    else match k with
      | .primary _ _ _ _ cs =>
        match keyColumnFault? cols cs with
        | some why => notCovered "ALTER TABLE" (why ++ " (" ++ name ++ ")") keyUsable
        | none => step q ks none cs "a primary key"
      | .foreign n _ t others _ _ _ cs => do
        let n := String.ofList (LetterCase.letterKey (n.getD ""))
        let to := (t.2.2.or t.1).getD ""
        let types := cs.map fun c => (cols.find? fun x => sameColumn x.1 c).bind (·.2)
        match (keyColumnFault? cols cs).or ((foreignFault? name to).or
            (if ((keyedBy name [] ks).filter (·.1.isSome)).length ≥ 64 then some "more than 64 foreign keys" else (known to).bind fun tcols => referenceFault? to tcols others types (primaryOf? to ks))) with
        | some why => notCovered "ALTER TABLE" (why ++ " (" ++ name ++ ")") "columns of the types and in the number of the primary key they refer to, of another table of the same project that has this key"
        | none =>
          let ks ← if n = "" then
              if knowsKeys name ks then .ok ((name, .key (some "") (some cs)) :: ks) else notCovered "ALTER TABLE" ("ADD FOREIGN KEY without a name on " ++ name ++ ", which can have the key of an earlier run already") kept
            else step q ks (some n) cs ("the foreign key " ++ n)
          .ok ((name, .refers to others types (known to)) :: ks)
  | .dropKey q n =>
    let k := n.map fun n => String.ofList (LetterCase.letterKey n)
    if q.getD false || hasKey? name k ks = some true then .ok ((name, .key k none) :: ks)
    else notCovered "ALTER TABLE" ("DROP of a key of " ++ name ++ " that is not known to be there") "IF EXISTS"
  | _ => .ok ks
where
  kept := "a table that the same script makes before; for a table that stays from run to run, DROP PRIMARY KEY IF EXISTS before ADD PRIMARY KEY, and ADD CONSTRAINT IF NOT EXISTS with a name for a foreign key"
  step (q : Option Bool) (ks : List (String × KeyFact)) (k : Option String) (cs : List String) (what : String) : V (List (String × KeyFact)) :=
    if q.getD false && hasKey? name k ks = some true then .ok ks
    else if q.getD false || hasKey? name k ks = some false then .ok ((name, .key k (some cs)) :: ks)
    else notCovered "ALTER TABLE" ("ADD of " ++ what ++ " to " ++ name ++ ", which has one already, or can have that of an earlier run; BigQuery then refuses the statement") kept

/-- 意味: テーブル `name`（`view` ならビュー）についての操作の後で、キーについて分かっていること。対象は、見えているテーブルで、ビューではない。一時テーブルでは、主キーだけを受け付ける。IF EXISTS と書かれ、無いと分かっているテーブルについては、何も変わらない。 -/
def Scope.rekeyed (s : Scope) (view gone : Bool) (name : String) (actions : List RawAction) : V (List (String × KeyFact)) :=
  if !actions.any (·.keys) || gone then .ok s.keys
  else if view then notCovered "ALTER VIEW" "a key" "a key of a table"
  else match s.table? name with
  | none => outside
  | some t =>
    if (Analyzer.nameParts? name).isNone && actions.any (fun | .addKey _ (.foreign ..) _ | .dropKey _ (some _) => true | _ => false) then outside
    else actions.foldlM (keyStep name (typed t) fun n => ((s.table? n).map typed).or (s.seen.lookup n |>.map fun cs => cs.map fun c => (c.1, c.2.bind (·.sql?)))) s.keys
where
  typed (t : ScopeTable) : List (String × Option Core.SqlType) := t.cols.map fun c => (c.1, c.2.sql?)
  outside : V (List (String × KeyFact)) := notCovered "ALTER TABLE" ("a key of " ++ name) "a key of the table of the node, or of a table project.dataset.table that its statements write, or a primary key of a temporary table"

/-- 意味: CREATE TABLE の文 `c` の後で、キーについて分かっていること。新しく作ったテーブルには、文に書かれた主キーと、対象なら、ツールが設定から書く外部キー（`Surroundings.owed`）のほかに、キーが無い。LIKE、COPY、CLONE が作ったものは、元のキーを引き継ぐ。前から在ったかもしれないものと、契約の述べる処理が書いたもの（`Scope.given`）では、分からず、前からのキーも、CREATE TABLE IF NOT EXISTS に書かれた主キーも、在るかもしれない。 -/
def Scope.madeKeys (s : Scope) (c : RawTable) : List (String × KeyFact) :=
  let name := pathName c.1.1.2.1
  let keep := c.1.1.2.2.2 == "CREATE_IF_NOT_EXISTS"
  let written : List (String × KeyFact) := c.1.2.2.2.1.toList.map fun p => (name, .key none (some p.2.2.2.2))
  if s.given.contains name then (name, .unsure) :: s.keys
  else if keep && (s.table? name).isSome then s.keys ++ (if (s.table? name).any (·.made) then [] else (name, .unsure) :: written)
  else if keep && !s.lacks name then (name, .unsure) :: written ++ s.keys
  else (if name = s.target then s.owed.flatMap fun k => [(name, .refers k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2), (name, .key (some "") (some k.1))] else []) ++ written ++
    (name, if c.2.1.1.isNone && c.2.1.2.isNone && (c.1.2.2.2.2.2.1.bind (·.1)).isNone then .fresh else (c.source?.map KeyFact.took).getD .unsure) :: s.keys

/-- An expiry of partitions is accepted for a table that the script made; of another table it is not known here who reads it, and from when on.

意味: テーブル `name`（`view` ならビュー）かその列の設定だけを変える ALTER。分割の期限は、スクリプトが作ったテーブルについてだけ受け付ける。日付か時刻で分割されていないと分かるなら断る（期限を NULL で無くす文も）。分割を引き継いだ元がスクリプトから見えなければ、後で確かめる（`Scope.needing`）。列は、テーブルの列が分かっていれば、
在ることを確かめる。 -/
def Scope.setOptions (s : Scope) (place : Option String) (view : Bool) (name : String) (actions : List RawAction) (quiet : Bool) : V (List Command × Scope) :=
  let kind := if view then "ALTER VIEW" else "ALTER TABLE"
  let os := actions.flatMap (·.only?.getD [])
  if os.any expiresPartitions && !(s.table? name).any (fun t => t.made || t.name == s.target) then
    notCovered kind ("partition_expiration_days of " ++ name) "a table that a statement before made; of another table, set the expiration where the table is declared"
  else withReasons ((if combined actions then [] else [.value "script" kind uncombined.1 uncombined.2]) ++ (if quiet && !view && actions.any (·.adjusts) then [.value "script" kind quietly.1 quietly.2] else []) ++ actions.flatMap (·.columnReasons) ++ alterReasons (!view) (os.filter (!expiresPartitions ·)) ++ (os.filter expiresPartitions).filterMap (fun o => valueReason o.2.1 o.2.2.1) ++
      ((s.table? name).toList.flatMap fun t => expiryReasons kind (os.any expiresPartitions) t.laid)) do
    let keys ← (mapV (fun t => mapV t.hasColumnOf actions) (s.table? name).toList).bind fun _ => s.rekeyed view (quiet && !view && s.lacks name) name actions
    ((Scope.needing { s with keys } false (os.any expiresPartitions) (s.laidOf name)).fades name os).passOver kind name (optionNotes (quiet && !view && s.lacks name) place kind name actions) (if view then "VIEW" else "TABLE") quiet

/-- 意味: 文の対象の種類（大文字）と名前。 -/
def grantObject (g : RawGrant) : String := (" ".intercalate g.2.1).map Char.toUpper ++ " " ++ pathName g.2.2.1

/-- 意味: 索引の文を短く書いたもの。例: `CREATE VECTOR INDEX i`。 -/
def RawIndex.said (x : RawIndex) : String := x.verb ++ " " ++ x.sort.getD "" ++ " INDEX " ++ pathName x.name

/-- 意味: 外部テーブルの設定 1 つを、モデルがどう扱うか。

* `rows` — どのファイルをどう読んで行にするか。行は、入力テーブルのどんな行でもよいものとするので、値は結果に関わらない。列と型は、文か宣言のとおりに読めることが前提の文に入る
* `drops` — ファイルの一部を、エラーにせずに捨てうること。行は、どんな行でもよいままだが、前提の文がこの設定の名前を挙げる
* `checked` — 値かほかの設定によって、読む文か作る文が失敗する。`filesFaults` が見る -/
inductive FilesRole where
  | rows
  | drops
  | checked
  deriving DecidableEq

/-- **Every option of an external table that the documentation lists (`external_table_option_list`), with what the model makes of it.** An option that is not here is refused.

意味: 外部テーブルを作る文の設定の一覧。説明と札（`describingOptions`）は、ほかのテーブルと同じに読み飛ばすので、ここには無い。`tags` は、ほかのテーブルと同じ根拠で断るので、ここに無い。 -/
def filesSettings : List (String × FilesRole) :=
  (["allow_jagged_rows", "allow_quoted_newlines", "bigtable_options", "compression", "date_format", "datetime_format", "decimal_target_types", "enable_list_inference", "enable_logical_types",
    "encoding", "enum_as_string", "field_delimiter", "file_set_spec_type", "json_extension", "preserve_ascii_control_characters", "projection_fields", "quote", "reference_file_schema_uri",
    "sheet_range", "skip_leading_rows", "source_column_match", "time_format", "time_zone", "timestamp_format"].map (·, .rows)) ++
  ["ignore_unknown_values", "max_bad_records"].map (·, .drops) ++
  ["expiration_timestamp", "format", "hive_partition_uri_prefix", "max_staleness", "metadata_cache_mode", "null_marker", "null_markers", "object_metadata", "require_hive_partition_filter", "uris"].map (·, .checked)

/-- 意味: 設定 `os` のうち、ファイルの一部を、エラーにせずに捨てうるものの名前。 -/
def filesDrops (os : List RawOption) : List String := (os.map (·.2.1)).filter fun n => filesSettings.lookup n == some .drops

/-- 意味: 作るものの名前。 -/
def RawObject.name : RawObject → String
  | .files c => pathName c.1.2.1
  | .model c => pathName c.1.2.1

/-- 意味: 保存した行を持たないものを作る文についての前提の文。 -/
def RawObject.note : RawObject → String
  | .files c => filesNote (pathName c.1.2.1) (c.1.2.2.2 == "CREATE_IF_NOT_EXISTS") (filesDrops c.2.1)
  | .model c => modelNote (pathName c.1.2.1) (c.1.2.2.2 == "CREATE_IF_NOT_EXISTS")

/-- 意味: 保存した行を持たないものを作る文 `x` についての前提の文。`s` は、文の前に見えるもの。前の文が作ったものを残すだけなら、そのことを言う（`stayNote`）。 -/
def Scope.objectNote (s : Scope) (x : RawObject) : String :=
  let (what, mode) := match x with | .files c => ("CREATE EXTERNAL TABLE", c.1.2.2.2) | .model c => ("CREATE MODEL", c.1.2.2.2)
  if mode == "CREATE_IF_NOT_EXISTS" && (s.object? x.name).any (·.there) then stayNote what x.name else x.note

/-- 意味: `RawAside` の文を短く書いたもの。例: `CREATE SCHEMA IF NOT EXISTS`。 -/
def RawAside.said : RawAside → String
  | .alter k _ => "ALTER " ++ k.said
  | .schema c => if c.1.1.2.2.2 == "CREATE_IF_NOT_EXISTS" then "CREATE SCHEMA IF NOT EXISTS" else "CREATE SCHEMA"
  | .model _ => "EXPORT MODEL"
  | .data _ => "EXPORT DATA"

/-- 意味: `RawAside` の文についての前提の文。`target` は、文を送るノードの名前。 -/
def RawAside.note (target : String) : RawAside → String
  | .alter k (path, a) => passedNote (RawAside.alter k (path, a)).said (pathName path) optionEffect
  | .schema c => passedNote (RawAside.schema c).said (pathName c.1.1.2.1) datasetEffect
  | .model c => passedNote (RawAside.model c).said (pathName c.1) exportEffect
  | .data c => passedNote (RawAside.data c).said target exportEffect

/-- 意味: 文が計算する問い合わせ。書き出すのは、その行だけである。 -/
def RawAside.queries : RawAside → List Command
  | .data (_, _, out, _, q) => [.query false ⟨out, q, false⟩]
  | _ => []

/-- 意味: 説明と札のうち、テーブルでないものにも付けられる設定の名前。 -/
def plainOptions : List String := describingOptions.filter (!ofTablesOnly ·)

/-- **Every option of a dataset that the documentation lists (`schema_option_list`)**, with what it does to later statements. An option that does something is refused, and so is one that is not here.

意味: データセットの設定のうち、説明と札のほかのもの。2 つ目は、後の文に及ぼすこと。無ければ、読み飛ばす。`location` は、データセットを作る文だけに書ける。ほかの場所のジョブで失敗することは、文が成功するという前提に入る。 -/
def datasetSettings : List (String × Option String) :=
  [ ("location", none),
    ("storage_billing_model", none),
    ("default_kms_key_name", some "a later statement needs the right to use the key"),
    ("default_partition_expiration_days", some "the rows of old partitions of tables made later disappear"),
    ("default_rounding_mode", some "tables made later round the values written to them in another way"),
    ("default_table_expiration_days", some "tables made later are gone after that time"),
    ("failover_reservation", some "the dataset can be written in another region from some time on, and a statement here then fails"),
    ("is_case_insensitive", some "names that differ in the case of letters then mean the same table"),
    ("is_primary", some "the dataset can be written in another region from then on, and a statement here then fails"),
    ("max_time_travel_hours", some "how far back a later statement can read the earlier rows of a table changes"),
    ("primary_replica", some "the dataset can be written in another region from then on, and a statement here then fails"),
    ("tags", some "rights can depend on tags, and a query over a wildcard table fails unless all its tables have the same tags") ]

/-- 意味: データセットとモデルなどの文に書かれていてもよい設定。データセットの設定は `datasetSettings` による。 -/
def RawAside.options : RawAside → List String
  | .alter .schema _ => plainOptions ++ ((datasetSettings.filter fun o => o.2.isNone && o.1 != "location").map (·.1))
  | .alter _ _ => plainOptions
  | .schema _ => plainOptions ++ (datasetSettings.filter (·.2.isNone)).map (·.1)
  | .model _ | .data _ => []

/-- 意味: 設定 `n` を断るときに、`RawAside` の文に受け付けるものとして挙げる文。データセットの設定なら、`n` が後の文に及ぼすことも述べる。 -/
def RawAside.instead (x : RawAside) (n : String) : String :=
  match x, datasetSettings.lookup n with
  | .schema _, some (some why) | .alter .schema _, some (some why) => ", ".intercalate x.options ++ " (" ++ n ++ ": " ++ why ++ ")"
  | _, _ => acceptedInstead x.options n

/-- 意味: 種類 `kind` のもの `name` を変えるか書き出す文が、前の文のためにいつも失敗することの理由。前の文が、それを消したか、別の種類のものとして作っていること。`quiet` は、IF EXISTS と書かれていること。 -/
def Scope.otherwise? (s : Scope) (kind name : String) (apart quiet : Bool) : Option (String × String) :=
  if let some other := s.alias? name apart then some (name ++ ", which can be the same as " ++ other ++ " of a statement before it", "one way to write the name") else
  match s.object? name apart with
  | none => none
  | some o =>
    if o.there then if o.kind.said = kind then none else some (name ++ ", which a statement before it makes as " ++ o.kind.said, "the kind of object that it is")
    else if quiet then none else some (name ++ ", which a statement before it drops", "an object that is there")

/-- 意味: `RawAside` の文を断る理由。 -/
def RawAside.fault? (s : Scope) (x : RawAside) : Option (String × String) :=
  let named (os : List RawOption) := (os.find? fun o => !(x.options.contains o.2.1 && o.2.2.1.isConstant)).map fun o => ("the option " ++ o.2.1, x.instead o.2.1)
  match x with
  | .alter k (path, actions, quiet) =>
    if let some r := s.otherwise? k.said (pathName path) (k = .schema) (quiet.getD false) then some r
    else if k ≠ .schema && ((Analyzer.nameParts? (pathName path)).isNone || (s.table? (pathName path)).isSome) then some ("the name " ++ pathName path, "a name project.dataset.name that is not the name of a table here")
    else actions.findSome? fun
      | .options os => named os
      | _ => some ("a change that is no SET OPTIONS", "SET OPTIONS")
  | .schema ((n, os), _) =>
    if n.2.2.1 ≠ "CREATE_DEFAULT_SCOPE" then some ("a scope", "a dataset that stays")
    else if n.2.2.2 ≠ "CREATE_DEFAULT" ∧ n.2.2.2 ≠ "CREATE_IF_NOT_EXISTS" then some ("OR REPLACE", "CREATE SCHEMA IF NOT EXISTS")
    else (s.makeFault? .schema (pathName n.2.1) n.2.2.2).or (named os)
  | .model c => s.otherwise? "MODEL" (pathName c.1) false false
  | .data _ => none

/-- 意味: 保存した行を持たないものの種類で、DROP の対象になるもの。 -/
def rowless : List (String × ObjectKind) := [("MODEL", .model), ("EXTERNAL TABLE", .files [] 0 false), ("VIEW", .view)]

/-- 意味: 索引の文についての前提の文。 -/
def RawIndex.note (x : RawIndex) : String := passedNote x.said (pathName x.table) (indexEffect (x.sort == some "SEARCH"))

/-- **What a statement asks to confirm because it, or a part of it, is passed over.**

意味: 文か、その一部を読み飛ばすことについての前提の文。文が言うこと（役割と相手、設定、列）と対象を挙げる。`s` は、文の前に見えるもの、`place` は、文の場所で、言うことの何かを縮めたか省いたときだけ書く（`shortly`）。読み飛ばすものが無い文では、空。 -/
def RawStmt.passedNotes (s : Scope) (place : Option String) : RawStmt → List String
  | .access false g => grantNotes place g.1 (fun all => g.2.2.2.map (keptText all)) (grantObject g)
  | .alter view (path, actions, quiet) =>
    if actions.all (·.only?.isSome) || actions.any (·.only?.isSome) then optionNotes (quiet.getD false && !view && s.lacks (pathName path)) place (if view then "ALTER VIEW" else "ALTER TABLE") (pathName path) actions else []
  | .options path os quiet => optionNotes (quiet.getD false && !false && s.lacks (pathName path)) place "ALTER TABLE" (pathName path) [.options os]
  | .create c => if s.idle c then [idleText c.name c.named] else if s.opens c then openText c.name :: describedNotes place c else describedNotes place c
  | .index x => [x.note]
  | .unstored x => [s.objectNote x]
  | .aside x => [x.note s.target]
  | .drop object quiet path _ => if (rowless.lookup object).isSome then [droppedNote ("DROP " ++ object ++ if quiet.getD false then " IF EXISTS" else "") (pathName path)] else []
  | _ => []

/-- 意味: 外部テーブルを作る文に書かれていてもよい設定の名前。 -/
def filesOptions : List String := plainOptions ++ filesSettings.map (·.1)

/-- 意味: 設定 `n` に書かれた値が、定数の FALSE であること。 -/
def saysFalse (o : RawOption) : Bool := (hoursFromNow.literal? o.2.2.1.msg >>= (·.get? "bool_value")) == some [.bool false]

/-- **What the options of an external table do beside choosing the rows.** Each of them makes a statement fail that the model would take for a normal one, or changes when the files are read.

意味: 外部テーブルを作る文の設定 `os` を断る理由。`parted` は、文に WITH PARTITION COLUMNS があること。 -/
def filesFaults (os : List RawOption) (parted : Bool) : List ReadRefusal :=
  let has (n : String) := os.any (·.2.1 == n)
  let no (found expected : String) : List ReadRefusal := [.value "script" "CREATE EXTERNAL TABLE" found expected]
  (os.flatMap fun o =>
    if o.2.1 == "expiration_timestamp" then if hoursFromNow o.2.2.1.msg || constantNull o.2.2.1.msg then [] else no "the option expiration_timestamp with another value" "a number of hours from now, or no expiration"
    else if o.2.1 == "require_hive_partition_filter" then if saysFalse o then [] else
      no "require_hive_partition_filter, with which a query without a filter on a partition column fails; whether a query has such a filter is not checked here" "FALSE, or no such option"
    else if o.2.1 == "max_staleness" || o.2.1 == "metadata_cache_mode" then
      no ("the option " ++ o.2.1 ++ ", with which a statement reads the list of the files as it was some time before") "no such option; without it every statement reads the files that are there"
    else if filesOptions.contains o.2.1 then (valueReason o.2.1 o.2.2.1).toList
    else [.value "ResolvedOptionProto" "name" o.2.1 (acceptedInstead filesOptions o.2.1)]) ++
  (if (os.map (·.2.1)).eraseDups.length ≠ os.length then no "an option that is written twice, which BigQuery refuses" "every option once" else []) ++
  (if has "uris" then [] else no "no option uris, which BigQuery requires" "uris") ++
  (if has "format" || has "object_metadata" then [] else no "no option format, which BigQuery requires" "format") ++
  (if has "hive_partition_uri_prefix" && !parted then no "hive_partition_uri_prefix without WITH PARTITION COLUMNS, which BigQuery refuses" "WITH PARTITION COLUMNS, or no such option" else []) ++
  (if has "null_marker" && has "null_markers" then no "null_marker together with null_markers, which BigQuery refuses" "one of the two" else [])

/-- **Every option of a model that the documentation lists** (the pages of CREATE MODEL). They say what is learned, where it runs and what a function answers with the model. The model of
Flowtract has nothing of this: that CREATE MODEL succeeds is a premise that is shown (`modelNote`), and an answer is known by an external contract alone. An option that is not here is refused.

意味: モデルを作る文の設定の名前。 -/
def modelOptions : List String :=
  ["ACCELERATOR_TYPE", "ACTIVATION_FN", "ADJUST_STEP_CHANGES", "APPROX_GLOBAL_FEATURE_CONTRIB", "AUTO_ARIMA", "AUTO_ARIMA_MAX_ORDER", "AUTO_ARIMA_MIN_ORDER", "AUTO_CLASS_WEIGHTS", "BATCH_NORM", "BATCH_SIZE",
    "BOOSTER_TYPE", "BUDGET_HOURS", "CALCULATE_P_VALUES", "CATEGORY_ENCODING_METHOD", "CLASS_WEIGHTS", "CLEAN_SPIKES_AND_DIPS", "COLSAMPLE_BYLEVEL", "COLSAMPLE_BYNODE", "COLSAMPLE_BYTREE",
    "CONTRIBUTION_METRIC", "DART_NORMALIZE_TYPE", "DATA_FREQUENCY", "DATA_SPLIT_COL", "DATA_SPLIT_EVAL_FRACTION", "DATA_SPLIT_METHOD", "DATA_SPLIT_TEST_FRACTION", "DECOMPOSE_TIME_SERIES",
    "DIMENSION_ID_COLS", "DISTANCE_TYPE", "DOCUMENT_PROCESSOR", "DROPOUT", "EARLY_STOP", "ENABLE_GLOBAL_EXPLAIN", "ENDPOINT", "ENDPOINT_IDLE_TTL", "EVALUATION_TASK", "FEEDBACK_TYPE",
    "FIT_INTERCEPT", "FORECAST_LIMIT_LOWER_BOUND", "FORECAST_LIMIT_UPPER_BOUND", "HIDDEN_UNITS", "HIERARCHICAL_TIME_SERIES_COLS", "HOLIDAY_REGION", "HORIZON", "HPARAM_TUNING_ALGORITHM",
    "HPARAM_TUNING_OBJECTIVES", "HUGGING_FACE_MODEL_ID", "HUGGING_FACE_TOKEN", "INCLUDE_DRIFT", "INPUT_LABEL_COLS", "INSTANCE_WEIGHT_COL", "IS_TEST_COL", "ITEM_COL", "KMEANS_INIT_COL",
    "KMEANS_INIT_METHOD", "KMS_KEY_NAME", "L1_REG", "L1_REG_ACTIVATION", "L2_REG", "LEARNING_RATE_MULTIPLIER", "LEARN_RATE", "LEARN_RATE_STRATEGY", "LOSS_REDUCTION", "LS_INIT_LEARN_RATE",
    "MACHINE_TYPE", "MAX_ITERATIONS", "MAX_PARALLEL_TRIALS", "MAX_REPLICA_COUNT", "MAX_TIME_SERIES_LENGTH", "MAX_TREE_DEPTH", "MIN_APRIORI_SUPPORT", "MIN_REL_PROGRESS", "MIN_REPLICA_COUNT",
    "MIN_SPLIT_LOSS", "MIN_TIME_SERIES_LENGTH", "MIN_TREE_CHILD_WEIGHT", "MODEL_GARDEN_MODEL_NAME", "MODEL_PATH", "MODEL_REGISTRY", "MODEL_TYPE", "NON_SEASONAL_ORDER", "NUM_CLUSTERS",
    "NUM_FACTORS", "NUM_PARALLEL_TREE", "NUM_PRINCIPAL_COMPONENTS", "NUM_TRIALS", "OPTIMIZATION_OBJECTIVE", "OPTIMIZER", "OPTIMIZE_STRATEGY", "PCA_EXPLAINED_VARIANCE_RATIO", "PCA_SOLVER",
    "PROMPT_COL", "PRUNING_METHOD", "RATING_COL", "REMOTE_SERVICE_TYPE", "RESERVATION_AFFINITY_KEY", "RESERVATION_AFFINITY_TYPE", "RESERVATION_AFFINITY_VALUES", "SCALE_FEATURES",
    "SEASONALITIES", "SPEECH_RECOGNIZER", "STANDARDIZE_FEATURES", "SUBSAMPLE", "TIME_SERIES_DATA_COL", "TIME_SERIES_ID_COL", "TIME_SERIES_LENGTH_FRACTION", "TIME_SERIES_TIMESTAMP_COL",
    "TOP_K_INSIGHTS_BY_APRIORI_SUPPORT", "TREE_METHOD", "TREND_SMOOTHING_WINDOW_SIZE", "USER_COL", "VERTEX_AI_MODEL_ID", "VERTEX_AI_MODEL_VERSION_ALIASES", "WALS_ALPHA", "WARM_START"]

/-- The formats whose files stand under a path of their own. The documentation names the pseudo column for the tables of Cloud Storage, Drive, Amazon S3 and Azure Blob
Storage; for Bigtable and for the table formats that keep metadata of their own it does not.

意味: 外部テーブルの設定 `os` に、疑似列 `_FILE_NAME` があると公式文書が述べる形式が、定数で書かれていること。 -/
def namesFiles (os : List RawOption) : Bool :=
  os.any fun o => o.2.1 == "format" && match hoursFromNow.literal? o.2.2.1.msg >>= (·.get? "string_value") with
    | some [.str s] => ["AVRO", "CSV", "GOOGLE_SHEETS", "JSON", "NEWLINE_DELIMITED_JSON", "ORC", "PARQUET"].contains s.toUpper
    | _ => false

/-- 意味: 名前 `name` の、保存した行を持たないものを作るか消す文を断る理由。`what` は文の種類。 -/
def Scope.objectFault? (s : Scope) (what name : String) : Option (String × String) :=
  if (Analyzer.nameParts? name).isNone || name.toList.contains '@' then some ("the name " ++ name, "a name project.dataset.name, without @")
  else if (s.table? name).isSome then some (match s.object? name with
    | some o => (name ++ ", which a statement before it in the same operation makes as " ++ o.kind.said, "one statement that makes the name, without one that takes it away or makes something else of it")
    | none => (name ++ ", which is a table here", "another name than that of a table; " ++ what ++ " does not take the place of a table"))
  else if s.ended.contains name then some (name ++ ", the name of a temporary table of an earlier job of the same node", "another name")
  else none

theorem Scope.objectFault?_unended {s : Scope} {what name : String} (h : s.objectFault? what name = none) : name ∉ s.ended := by
  unfold Scope.objectFault? at h
  repeat' split at h
  all_goals first | (cases h; done) | (rename_i h1; simpa using h1)

/-- 意味: 種類 `kind` の `name` を消す文の、形式モデルの文。IF EXISTS を付けてビューを消す文が成功すれば、その名前のものは何も無いので、名前を空ける文とする。ほかの文では、無い。 -/
def ObjectKind.freed (kind : ObjectKind) (name : String) (quiet : Bool) : List Command := if quiet && kind.said == "VIEW" then [.drop name true] else []

/-- **Dropping one that is not there fails**, with IF EXISTS it does nothing. Of a name that no statement before speaks of nothing is known: that it was there is among what the note
of the statement asks to confirm.

After DROP VIEW IF EXISTS the name is free: a table of this name makes the statement fail (`Translate.kindFault?` refuses it where the pipeline makes that table), and otherwise nothing is left under it. The command says so (`ObjectKind.freed`), so that CREATE VIEW
without OR REPLACE can follow. Without IF EXISTS the statement fails in the first run, and CREATE VIEW without OR REPLACE stays refused after it.

意味: 保存した行を持たない種類 `kind` のものを消す文。後のノードがその名前を使うかどうかは、ここでは分からない。使うものを誰がいつ作るかは、`Translate.makerFault?` が見る。外部テーブルとビューは、
自分の名前のものだけを受け付ける。`quiet` は、IF EXISTS と書かれていること。 -/
def Scope.dropObject (s : Scope) (kind : ObjectKind) (name : String) (quiet : Bool) (notes : List String) : V (List Command × Scope) :=
  let what := "DROP " ++ kind.said
  match s.objectFault? what name with
  | some (a, b) => notCovered what a b
  | none =>
    if kind.said ≠ "MODEL" ∧ name ≠ s.target then notCovered what name "the view or the external table that the same operation makes again under its own name"
    else if let some other := s.alias? name false then notCovered what (name ++ ", which can be the same as " ++ other ++ " of a statement before it") "one way to write the name"
    else match s.object? name with
    | none => if s.dropped.contains name && !quiet then notCovered what (name ++ ", which a statement before it drops as a table, so that this statement fails in every run") "IF EXISTS" else gone
    | some o =>
      if o.kind.said ≠ kind.said then notCovered what (name ++ ", which a statement before it makes or drops as " ++ o.kind.said) "one kind of object for a name"
      else if !o.there && !quiet then notCovered what (name ++ ", which a statement before it drops, so that this statement fails in every run") "IF EXISTS"
      else gone
where
  gone := .ok (kind.freed name quiet, { s with notes := s.notes ++ notes, objects := { name, kind, there := false } :: s.objects, kinds := s.kinds ++ [(name, kind.said)] })

/-- 意味: 外部テーブルの列の定義 `d` を断る理由のうち、`columnReasons` のほかのもの。既定の値は、書く文の無い外部テーブルには付けられない。長さ、桁数、中の欄の設定は、新しいテーブルの列と同じものだけを
読む。 -/
def filesColumnReasons (d : RawColumn) : List ReadRefusal :=
  (if d.2.2.2.2.2.isSome then [.value "script" "CREATE EXTERNAL TABLE" ("a default value for the column " ++ d.1 ++ ", though no statement writes a row of an external table") "no DEFAULT"] else []) ++ (columnLimit none d).reasons

/-- **An external table** is no table of the model that holds rows: it is a query on an input of its own (`filesOf`), evaluated anew by every statement that reads it. A
column with NOT NULL, a length or a precision gives no premise about the files: nothing is assumed that the documentation does not promise.

Without a list of columns BigQuery takes them from the files. What is known then is only what the project declares (`Translate.filesColumns`).

意味: CREATE EXTERNAL TABLE の文。列は、列の一覧、WITH PARTITION COLUMNS の列の順に並ぶ。列の一覧の無い文（自動検出）では、列を空とする。 -/
def Scope.filesOf (s : Scope) (c : RawFiles) : V (List Command × Scope) :=
  let what := "CREATE EXTERNAL TABLE"
  let ((_, path, scope, mode), options, defs, _, like, _, _, parts) := c  -- the value table and the default collation are refused by `filesRule`; the connection is among what the note asks
  let name := pathName path
  let all := defs ++ parts.getD []
  let shape := all.map fun d => (d.1, d.2.1)
  let cols := all.map fun d => d.2.2.2.2.1
  match (s.objectFault? what name).or (s.makeFault? (.files cols (parts.getD []).length (namesFiles options)) name mode) with
  | some (a, b) => notCovered what a b
  | none =>
    withReasons (filesFaults options parts.isSome ++ all.flatMap fun d => columnReasons d ++ filesColumnReasons d) do
    if scope ≠ "CREATE_DEFAULT_SCOPE" then notCovered what "TEMP" "an external table that stays"
    else if mode ≠ "CREATE_DEFAULT" ∧ mode ≠ "CREATE_OR_REPLACE" ∧ mode ≠ "CREATE_IF_NOT_EXISTS" then refuse (.value "ResolvedCreateStatementProto" "create_mode" mode "a known mode")
    else if like.any (·.1.isSome) then notCovered what "LIKE" "a list of columns"
    else if parts.any (·.isEmpty != defs.isEmpty) then notCovered what "WITH PARTITION COLUMNS where only one of the two, the columns of the files or the partition columns, are listed" "both lists, or none of them"
    else if let some x := cols.find? (·.type.sql?.isNone) then notCovered what ("the column " ++ x.name ++ " of a type whose values the model does not have") "columns of types that can be read, or a view of the files that is made outside"
    else if shape ≠ cols.map (fun c => (c.name, c.type)) then refuse (.inconsistent "ResolvedColumnDefinitionProto" "a column with two names or types")
    else match LetterCase.sameLetters? (shape.map (·.1)) with
      | some (a, b) => notCovered what ("the columns " ++ a ++ " and " ++ b ++ ", which differ at most in the case of letters") "names that differ in more"
      | none => .ok ([], { s with notes := s.notes ++ [s.objectNote (.files c)], objects := s.make { name, kind := .files cols (parts.getD []).length (namesFiles options) } mode, kinds := s.kinds ++ [(name, "EXTERNAL TABLE")] })

/-- 意味: スクリプトが作るか消すモデルの名前。後で消したものも入る。 -/
def Scope.modelNames (s : Scope) : List String := ((s.objects.filter fun o => o.kind.said == "MODEL").map (·.name)).eraseDups

/-- 意味: スクリプトの後に無いと分かっているモデルの名前。 -/
def Scope.goneModels (s : Scope) : List String := s.modelNames.filter fun n => (s.object? n).any fun o => !(o.there && o.kind.said == "MODEL")

/-- 意味: スクリプトが作って残すビューの名前。 -/
def Scope.viewNames (s : Scope) : List String := (s.present.filter fun o => o.kind.said == "VIEW").map (·.name)

/-- 意味: CREATE TABLE か CREATE VIEW の文の後の、保存した行を持たないものについての記録。 -/
def Scope.shown (s : Scope) (c : RawTable) : List ScopeObject := if c.view then s.make { name := c.name, kind := .view } c.mode else s.objects

/-- **A model has no rows.** The query of AS is a statement that has to succeed, as any other; what is learned from it is not part of the model.

意味: CREATE MODEL の文。残る文は、学習に使う問い合わせだけである。 -/
def Scope.modelOf (s : Scope) (c : RawModel) : V (List Command × Scope) :=
  let what := "CREATE MODEL"
  let ((_, path, scope, mode), options, out, query, several, _, _, _, _, _) := c  -- TRANSFORM, REMOTE, the connection, INPUT and OUTPUT: what is learned and answered (`modelNote`)
  let name := pathName path
  match (s.objectFault? what name).or (s.makeFault? .model name mode) with
  | some (a, b) => notCovered what a b
  | none =>
    if scope ≠ "CREATE_DEFAULT_SCOPE" then notCovered what "TEMP" "a model that stays"
    else if mode ≠ "CREATE_DEFAULT" ∧ mode ≠ "CREATE_OR_REPLACE" ∧ mode ≠ "CREATE_IF_NOT_EXISTS" then refuse (.value "ResolvedCreateStatementProto" "create_mode" mode "a known mode")
    else if !several.isEmpty then notCovered what "several named queries in AS (…)" "one query after AS"
    else if let some o := options.find? fun o => !modelOptions.contains (o.2.1.map Char.toUpper) then
      notCovered what ("the option " ++ o.2.1 ++ ", which the documentation of CREATE MODEL does not list") "an option that it lists"
    else if options.any fun o => !o.2.2.1.isConstant then notCovered what "an option that is computed" "constants"
    else if (options.map (·.2.1.map Char.toUpper)).eraseDups.length ≠ options.length then notCovered what "an option that is written twice, which BigQuery refuses" "every option once"
    else .ok ((query.toList.map fun q => .query false ⟨out, q, false⟩), { s with notes := s.notes ++ [s.objectNote (.model c)], objects := s.make { name, kind := .model } mode, kinds := s.kinds ++ [(name, "MODEL")] })

/-- 意味: `RawAside` の文の後の、保存した行を持たないものについての記録。データセットを作る文だけが変える。 -/
def Scope.besides (s : Scope) : RawAside → List ScopeObject
  | .schema c => s.make { name := pathName c.1.1.2.1, kind := .schema } c.1.1.2.2.2
  | _ => s.objects

/-- 意味: `RawAside` の文が、在るものとして変えるか書き出すモデルの名前。 -/
def RawAside.models : RawAside → List String
  | .alter .model a => [pathName a.1]
  | .model c => [pathName c.1]
  | _ => []

/-- 意味: `RawAside` の文が、設定を変えるか書き出す、モデルかマテリアライズドビューの名前と、文に書かれた種類。データセットの文などでは「なし」。 -/
def RawAside.object? : RawAside → Option (String × String)
  | .alter .schema _ | .schema _ | .data _ => none
  | .alter k a => some (pathName a.1, k.said)
  | .model c => some (pathName c.1, "MODEL")

/-- 意味: 見えるもの `s` が、スクリプトの扱うモデルについて言うこと。作るか消すモデルの名前（`true`）と、在るものとして変えるか書き出すモデルの名前（`false`）。 -/
def Scope.told (s : Scope) : List (Bool × String) := ((s.objects.filter (·.kind.said == "MODEL")).map fun o => (true, o.name)) ++ s.altered.map (false, ·)

/-- 意味: 文 `st` が、作るか消すモデルの名前（`true`）と、在るものとして変えるか書き出すモデルの名前（`false`）。問い合わせの中で使うモデルは入らない。 -/
def RawStmt.models : RawStmt → List (Bool × String)
  | .unstored (.model c) => [(true, pathName c.1.2.1)]
  | .drop object _ path _ => if object = "MODEL" then [(true, pathName path)] else []
  | .aside x => x.models.map (false, ·)
  | _ => []

/-- **A statement beside the tables** changes nothing that a query reads. The query of an EXPORT DATA has to succeed, as any other.

意味: `RawAside` の文。残る文は、EXPORT DATA の問い合わせだけである。 -/
def Scope.asideOf (s : Scope) (x : RawAside) : V (List Command × Scope) :=
  match x.fault? s with
  | some (a, b) => notCovered x.said a b
  | none => .ok (x.queries, { s with notes := s.notes ++ [x.note s.target], objects := s.besides x, altered := s.altered ++ x.models, kinds := s.kinds ++ x.object?.toList })

/-- 題名: テーブルの行にも列にも関わらない文は、読めれば、前提の文を 1 つ残し、作ったデータセットを記録するほかに、見えるものを何も変えない。実行する文として残るのは、EXPORT DATA の問い合わせだけである

変数:
* `s` — 文の前に見えるもの
* `x` — 読んだ文。例: `CREATE SCHEMA IF NOT EXISTS`
* `r` — 文を読んだ結果 -/
theorem asideOf_ok {s : Scope} {x : RawAside} {r : List Command × Scope} (h : s.asideOf x = .ok r) :
    r = (x.queries, { s with notes := s.notes ++ [x.note s.target], objects := s.besides x, altered := s.altered ++ x.models, kinds := s.kinds ++ x.object?.toList }) := by
  unfold Scope.asideOf at h
  split at h
  · cases h
  · cases h; rfl

theorem dropObject_unended {s : Scope} {kind : ObjectKind} {name : String} {quiet : Bool} {notes : List String} {r : List Command × Scope} (h : s.dropObject kind name quiet notes = .ok r) :
    name ∉ s.ended := by
  unfold Scope.dropObject at h
  dsimp only at h
  split at h
  · cases h
  · exact Scope.objectFault?_unended ‹_›

theorem dropObject_ok {s : Scope} {kind : ObjectKind} {name : String} {quiet : Bool} {notes : List String} {r : List Command × Scope} (h : s.dropObject kind name quiet notes = .ok r) :
    r = (kind.freed name quiet, { s with notes := s.notes ++ notes, objects := { name, kind, there := false } :: s.objects, kinds := s.kinds ++ [(name, kind.said)] }) ∧ (quiet = false → (s.object? name).all (·.there) = true) ∧
      (s.object? name).all (·.kind.said == kind.said) = true := by
  unfold Scope.dropObject Scope.dropObject.gone at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i e
    split at h
    · cases h
    · injection h with h; subst h; simp [e]
  · rename_i o e
    split at h
    · cases h
    split at h
    · cases h
    rename_i h1 h2
    injection h with h; subst h
    refine ⟨rfl, fun hq => ?_, by simpa [e] using h1⟩
    subst hq
    simpa [e] using h2

/-- 題名: 読めた CREATE EXTERNAL TABLE は、実行する文を何も残さず、前提の文と、列の分かった外部テーブルを 1 つ残す

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE EXTERNAL TABLE の文
* `r` — 文を読んだ結果 -/
theorem filesOf_ok {s : Scope} {c : RawFiles} {r : List Command × Scope} (h : s.filesOf c = .ok r) :
    r = ([], { s with
      notes := s.notes ++ [s.objectNote (.files c)]
      objects := s.make { name := pathName c.1.2.1, kind := .files ((c.2.2.1 ++ c.2.2.2.2.2.2.2.getD []).map fun d => d.2.2.2.2.1) (c.2.2.2.2.2.2.2.getD []).length (namesFiles c.2.1) } c.1.2.2.2
      kinds := s.kinds ++ [(pathName c.1.2.1, "EXTERNAL TABLE")] }) := by
  unfold Scope.filesOf at h
  dsimp only at h
  split at h
  · cases h
  · replace h := (withReasons_ok.1 h).2
    repeat' split at h
    all_goals cases h
    rfl

/-- 題名: 読めた CREATE MODEL は、学習に使う問い合わせだけを実行する文として残し、前提の文を加える

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE MODEL の文
* `r` — 文を読んだ結果 -/
theorem modelOf_ok {s : Scope} {c : RawModel} {r : List Command × Scope} (h : s.modelOf c = .ok r) :
    r = (c.2.2.2.1.toList.map fun q => .query false ⟨c.2.2.1, q, false⟩, { s with
      notes := s.notes ++ [s.objectNote (.model c)]
      objects := s.make { name := pathName c.1.2.1, kind := .model } c.1.2.2.2
      kinds := s.kinds ++ [(pathName c.1.2.1, "MODEL")] }) := by
  unfold Scope.modelOf at h
  dsimp only at h
  split at h
  · cases h
  · repeat' split at h
    all_goals cases h
    rfl

theorem filesFaults_nil {os : List RawOption} {parted : Bool} (h : filesFaults os parted = []) :
    (∀ o ∈ os, o.2.1 ∈ filesOptions ∧ (o.2.1 = "require_hive_partition_filter" → saysFalse o = true) ∧ o.2.1 ≠ "max_staleness" ∧ o.2.1 ≠ "metadata_cache_mode") ∧
      ((∃ o ∈ os, o.2.1 = "hive_partition_uri_prefix") → parted = true) := by
  unfold filesFaults at h
  dsimp only at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, h2⟩, -⟩ := h
  constructor
  · intro o ho
    have h := List.flatMap_eq_nil_iff.1 h1 o ho
    split at h
    · rename_i e; rw [beq_iff_eq] at e; rw [e]; exact ⟨by decide, nofun, by decide, by decide⟩
    split at h
    · rename_i e; rw [beq_iff_eq] at e; rw [e]
      split at h
      · rename_i hf; exact ⟨by decide, fun _ => hf, by decide, by decide⟩
      · cases h
    split at h
    · cases h
    rename_i h3 h4
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3 h4
      exact ⟨by simpa using hc, fun e => absurd e h3, h4.1, h4.2⟩
    · cases h
  · rintro ⟨o, ho, e⟩
    have : (os.any (·.2.1 == "hive_partition_uri_prefix")) = true := List.any_eq_true.2 ⟨o, ho, by simp [e]⟩
    cases parted with
    | true => rfl
    | false => rw [ite_eq_left (by simp only [this, Bool.not_false, Bool.and_self])] at h2; cases h2

/-- 題名: 読めた CREATE EXTERNAL TABLE の設定は、どれも扱いを決めた一覧（`filesSettings`、説明と札）にある。分割の列での絞り込みを求める設定は FALSE だけで、古いファイルの一覧を使わせる設定は無い

意味: 一覧に無い設定を持つ文は、読まれない。一部の行や値を落としうる設定（`filesDrops`）は、前提の文が名前を挙げる。

変数:
* `s` — 文の前に見えるもの
* `c` — 読んだ文。例: `CREATE EXTERNAL TABLE p.d.f (a INT64) OPTIONS (format = 'CSV', uris = ['gs://b/*'])`
* `r` — 文を読んだ結果 -/
theorem filesOf_options {s : Scope} {c : RawFiles} {r : List Command × Scope} (h : s.filesOf c = .ok r) :
    (∀ o ∈ c.2.1, o.2.1 ∈ filesOptions ∧ (o.2.1 = "require_hive_partition_filter" → saysFalse o = true) ∧ o.2.1 ≠ "max_staleness" ∧ o.2.1 ≠ "metadata_cache_mode") ∧
      ((∃ o ∈ c.2.1, o.2.1 = "hive_partition_uri_prefix") → c.2.2.2.2.2.2.2.isSome = true) := by
  unfold Scope.filesOf at h
  dsimp only at h
  split at h
  · cases h
  · exact filesFaults_nil (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).1

/-- 題名: 読めた CREATE MODEL の設定は、どれも公式の文書が挙げるもの（`modelOptions`）で、値は定数である

変数:
* `s` — 文の前に見えるもの
* `c` — 読んだ文。例: `CREATE MODEL p.d.m OPTIONS (model_type = 'linear_reg') AS SELECT …`
* `r` — 文を読んだ結果 -/
theorem modelOf_options {s : Scope} {c : RawModel} {r : List Command × Scope} (h : s.modelOf c = .ok r) :
    ∀ o ∈ c.2.1, o.2.1.map Char.toUpper ∈ modelOptions ∧ o.2.2.1.isConstant = true := by
  unfold Scope.modelOf at h
  dsimp only at h
  intro o ho
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hn
  split at h
  · cases h
  rename_i hk
  exact ⟨by simpa using List.find?_eq_none.1 (Option.eq_none_iff_forall_ne_some.2 fun x hx => hn x hx) o ho, Classical.byContradiction fun hf => hk (List.any_eq_true.2 ⟨o, ho, by simp [hf]⟩)⟩

/-- 題名: 読めた CREATE SCHEMA と、データセット、モデル、マテリアライズドビューの SET OPTIONS の設定は、どれも、後の文の結果に関わらないと決めた一覧（`RawAside.options`）にあり、値は定数である

変数:
* `s` — 文の前に見えるもの
* `x` — 読んだ文。例: `CREATE SCHEMA IF NOT EXISTS`
* `r` — 文を読んだ結果
* `os` — 文に書かれた設定の並び -/
theorem asideOf_options {s : Scope} {x : RawAside} {r : List Command × Scope} (h : s.asideOf x = .ok r) {os : List RawOption}
    (ho : (∃ c, x = .schema c ∧ os = c.1.2) ∨ ∃ k a, x = .alter k a ∧ .options os ∈ a.2.1) : ∀ o ∈ os, o.2.1 ∈ x.options ∧ o.2.2.1.isConstant = true := by
  unfold Scope.asideOf at h
  split at h
  · cases h
  rename_i hf
  have named (hn : (os.find? fun o => !(x.options.contains o.2.1 && o.2.2.1.isConstant)) = none) : ∀ o ∈ os, o.2.1 ∈ x.options ∧ o.2.2.1.isConstant = true := by
    intro o ho
    simpa using List.find?_eq_none.1 hn o ho
  apply named
  unfold RawAside.fault? at hf
  dsimp only at hf
  rcases ho with ⟨c, rfl, rfl⟩ | ⟨k, a, rfl, ha⟩
  · dsimp only at hf
    split at hf
    · cases hf
    split at hf
    · cases hf
    exact Option.map_eq_none_iff.1 (Option.or_eq_none_iff.1 hf).2
  · dsimp only at hf
    split at hf
    · cases hf
    split at hf
    · cases hf
    exact Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 hf _ ha)

/-- For a property of a scope that a statement about something without rows does not touch: it changes `notes`, `objects`, `kinds` and `altered` only. -/
macro "unstored" : tactic => `(tactic| (intro r h; first
  | (with_reducible have k := dropObject_ok h); obtain ⟨k, -⟩ := k; subst k; clear h; first | exact fun _ h => h | exact List.subset_append_left _ _ | rfl | exact fun _ h => .inl h
  | (with_reducible have k := filesOf_ok h); subst k; clear h; first | exact fun _ h => h | exact List.subset_append_left _ _ | rfl | exact fun _ h => .inl h
  | (with_reducible have k := asideOf_ok h); subst k; clear h; first | exact fun _ h => h | exact List.subset_append_left _ _ | rfl | exact fun _ h => .inl h
  | (with_reducible have k := modelOf_ok h); subst k; clear h; first | exact fun _ h => h | exact List.subset_append_left _ _ | rfl | exact fun _ h => .inl h))

/-- 意味: 文 `st` が、実行する文を何も残さないときの、それについての前提の文。`s` は、文の前に見えるもの。 -/
def RawStmt.silentNotes (s : Scope) (place : Option String) (st : RawStmt) : List String :=
  (match st with
    | .alter _ (path, actions, _) => if actions.all (·.only?.isSome) then [] else [s.idleNote place (pathName path) actions]
    | _ => []) ++ st.passedNotes s place

/-- 題名: 契約による関数の読み替えは、文についての前提を変えない -/
theorem coded_notes (env : Env) (node : String) (st : RawStmt) (s : Scope) (place : Option String) :
    (st.coded env node).passedNotes s place = st.passedNotes s place ∧ (st.coded env node).silentNotes s place = st.silentNotes s place := by
  unfold RawStmt.coded
  split
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Only a function in SQL is kept as a text. -/
theorem template_sql {name language : String} {names : List String} {signature : Msg} {type : Option Ty} {code : Option String} {body : Option Msg} {t : ScopeTemplate}
    (h : template? name language names signature type code body = some t) : language = "SQL" := by
  unfold template? at h
  by_cases e : language = "SQL"
  · exact e
  · simp [e] at h

theorem coded_function {env : Env} {node : String} {st : RawStmt} (h : ∃ f, st.coded env node = .function f) : ∃ f, st = .function f := by
  cases st with
  | function f => exact ⟨f, rfl⟩
  | _ => obtain ⟨f, h⟩ := h; cases h

/-- A statement that defines no function stays as it was written. -/
theorem coded_same {env : Env} {node : String} {st : RawStmt} (h : ∀ f, st ≠ .function f) : st.coded env node = st := by
  cases st with
  | function f => exact absurd rfl (h f)
  | _ => rfl

/-- A contract for a function turns no other statement into one that makes a table. -/
theorem coded_create {env : Env} {node : String} {st : RawStmt} {c : RawTable} (h : st.coded env node = .create c) : st = .create c := by
  cases st with
  | function f =>
    unfold RawStmt.coded at h
    dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h
  | _ => exact h

/-- 意味: 読み取りの結果が、受け付けられないこと。 -/
def Refused (m : V (List Command × Scope)) : Prop := ∀ y, m ≠ .ok y

/-- 題名: JavaScript の一時的な関数を作る文が受け付けられるのは、その名前、本体、読み込むファイル、型についての契約があるときだけである

**Without a contract the statement is refused**, so no call of such a function gets a meaning that nobody stated.

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `node` — ノードの名前
* `f` — CREATE FUNCTION の写し
* `x` — 実行する文と、次の文の前に見えるもの -/
theorem coded_accepted {env : Env} {s : Scope} {node : String} {f g : RawFunction} {x : List Command × Scope} (hg : (RawStmt.function f).coded env node = .function g)
    (hj : isJavaScript f.2.2.2.2.2.2.1 = true) (ht : f.1.2.2.1 = "CREATE_TEMP") (h : s.functionOf g = .ok x) :
    ∃ c ts call, f.2.2.2.2.2.2.2.1.bind (codeKey? f.2.2.2.1 f.2.2.2.2.2.2.2.2.2.2.1) = some c ∧ parameterTypes? f.2.2.2.2.1.msg = some ts ∧ env.codes node (pathName f.1.2.1) c ts f.2.2.1 (saysVaries f.2.2.2.2.2.2.2.2.2.2.2.2.1) = some call := by
  obtain ⟨⟨u, path, scope, mode⟩, explicit, type, names, signature, v, language, code, parts, body, rest⟩ := f
  dsimp only at hj ht ⊢
  subst ht
  have hr : ∀ {α : Type} {r : ReadRefusal} {k : α → V (List Command × Scope)}, Refused ((refuse r : V α) >>= k) := fun _ h => by cases h
  have hb : ∀ {α : Type} {m : V α} {k : α → V (List Command × Scope)}, (∀ a, Refused (k a)) → Refused (m >>= k) := fun hk y hy => by
    obtain ⟨a, -, h2⟩ := bind_ok.1 hy
    exact hk a y h2
  have hi : ∀ {c : Prop} [Decidable c] {a b : V (List Command × Scope)}, (c → Refused a) → (¬c → Refused b) → Refused (if c then a else b) :=
    fun ha hb => by split <;> first | exact ha ‹_› | exact hb ‹_›
  have refused : Refused (s.functionOf ((u, path, "CREATE_TEMP", mode), explicit, type, names, signature, v, language, code, parts, body, rest)) := by
    unfold Scope.functionOf notCovered
    dsimp only
    repeat' first
      | exact fun _ _ => absurd hj ‹_›
      | with_reducible refine hi (fun _ => ?_) fun _ => ?_
      | with_reducible exact hr
      | with_reducible refine hb fun _ => ?_
      | split
    all_goals
      intro y hy
      first
        | cases hy; done
        | (rename_i ht; exact absurd (template_sql ht ▸ hj) (by decide +kernel))
        | simp_all
  unfold RawStmt.coded at hg
  dsimp only at hg
  split at hg
  · rename_i c ts hc hs
    split at hg
    · rename_i call hcall
      split at hc
      · exact ⟨c, ts, call, hc, hs, hcall⟩
      · cases hc
    · cases hg; exact (refused _ h).elim
  · cases hg; exact (refused _ h).elim

/-- 意味: 走査の行に、式を 1 つずつ加える走査。1 つの射影にサブクエリを 2 つ並べない。 -/
def Scan.withEach (i : Scan) (cs : List (Col × Expr)) : Scan := cs.foldl (fun s c => s.plus [c]) i

/-- **A query for the errors on rows that are dropped.**

意味: 走査 `i` の行を条件がすべて落とすときに、式 `es` を計算する問い合わせ。`b` は、使ってよい列の番号。結果は、いつも 0 行。条件が落とす行の
上の式のエラーを、問い合わせとして許すためにある。列と定数はエラーにならないので、除く。 -/
def onDropped (b : ColId) (i : Scan) (es : List Expr) : List Command :=
  let es := es.filter fun e => match e with
    | .col .. | .lit .. => false
    | _ => true
  let cs := es.zipIdx.map fun (e, k) => ((⟨b + k, "$query", "value" ++ toString k, e.type⟩ : Col), e)
  if cs.isEmpty then [] else
    [.query true ⟨cs.map fun c => (c.1.name, c.1), Scan.withEach (.filter (Build.hd i.head.all) i Build.no) cs, false⟩]

/-- 意味: どの式も計算しない走査であること。テーブルか 1 行か、それらを条件なしで並べたものか、それに変数の値を足したもの。早く計算されて困るものが、中に無い。 -/
def Scan.bare : Scan → Bool
  | .singleRow _ | .table .. => true
  | .join _ "INNER" l r none _ => l.bare && r.bare
  | .project _ [(c, .subquery _ "SCALAR" [] none (.table _ n _ _))] i => c.table = n && Core.isVariable n && i.bare
  | _ => false

/-- 意味: 種類 `side` のどの行にも、条件なしで当てはまる句があること。 -/
def Clause.always (cs : List Clause) (side : Side) : Bool := cs.any fun c => c.side = side && match c.cond with
  | .lit _ (.bool true) .. => true
  | _ => false

/-- **The statement may do nothing with a row of its source.** A row without a partner in the table is used by a clause WHEN NOT MATCHED [BY TARGET]
without a condition, one with a partner by a clause WHEN MATCHED without a condition; where ON is FALSE no row has a partner.

意味: ソースの行の中に、どの句にも使われないものがありうること。そのような行は、問い合わせの WHERE や結合が落とす行と同じである。 -/
def Clause.spares (on : Expr) (cs : List Clause) : Bool :=
  !Clause.always cs .source || !(Clause.always cs .both || match on with
    | .lit _ (.bool false) .. => true
    | _ => false)

/-- **A limit of a column is applied to the rows that are written.** The digits of a column and the limits inside of it are computed by the store, not by an
expression of the statement, so they are not among what an engine may compute early.

意味: 列ごとの新しい値の式の並びから、列の制限を当てはめる計算を除いたもの。文に書かれた式だけが残る。 -/
def Target.authored (t : Target) (es : List (Option Expr)) : List (Option Expr) :=
  es.zipIdx.map fun e => e.1.map ((t.limits[e.2]?).getD {}).before

/-- 意味: UPDATE と MERGE の新しい値（列の制限を当てはめる前のもの）と、句の条件を、それを使わない行の上でも計算することがある、という問い合わせ。句の値は、句の種類に応じて、
対応する組、テーブルの行、ソースの行の上で計算する。文が使わないソースの行がありうるなら、そのような計算が無くても、ソースを、行をすべて落とす条件の
もとで読む問い合わせを置く。 -/
def Target.beside (t : Target) (d : Dml) : List Command :=
  let b := above (d.ids t)
  match d with
  | .update _ sets => onDropped b t.scan ((t.authored sets).filterMap id)
  | .merge s on cs =>
    let of (side : Side) : List Expr := (cs.filter (·.side = side)).flatMap fun c => c.cond :: (t.authored (c.values.map some)).filterMap id
    let pairs := onDropped b (.join (Build.hd (t.scan.head.all ++ s.head.all)) "INNER" t.scan s (some on) false) (of .both)
    let sources := onDropped b s (of .source)
    -- either of them reads the source below a join or a condition already
    let alone := if pairs.isEmpty && sources.isEmpty && !s.bare && Clause.spares on cs then
        let c : Col := ⟨b, "$query", "value0", trueExpr.type⟩
        [.query true ⟨[(c.name, c)], .project ⟨s.head.all ++ [c], false, []⟩ [(c, trueExpr)] (.filter (Build.hd s.head.all) s Build.no), false⟩]
      else []
    pairs ++ onDropped b t.scan (of .target) ++ sources ++ alone
  | _ => []

/-- 意味: 行を変える文と、その前に置く、落とす行の上の計算。 -/
def Target.changed (t : Target) (d : Dml) : List Command := t.beside d ++ [.dml t d]

/-- **The commands of a statement**, and what the next one sees.

意味: 読んだ文を、`Command` の並びにする。`joined` は、ソースの行に値を足す変数のテーブル。`place` は、文の場所。ソースの無い UPDATE と DELETE では、変数の行だけをソースに
持つ MERGE にする。`ON` はいつも TRUE で、文の条件は句の条件になる。ソースはちょうど 1 行なので、条件を満たす行だけが、1 回ずつ変わる。 -/
def RawStmt.commands (s : Scope) (place : Option String) (joined : List (Col × String)) : RawStmt → V (List Command × Scope)
  | .query q => .ok ([.query false q], s)
  | .insert t mode cols src out rows _ => do
    let (t, x) ← s.targetOf t
    if mode ≠ "OR_ERROR" then refuse (.value "ResolvedInsertStmtProto" "insert_mode" mode "OR_ERROR")
    match src, rows with
    | some q, [] => do
      let row ← Scope.rowOf t x.defaults cols (out.map fun c => (.inr (.col c false) : RawValue))
      .ok ([.dml t (.insert [(q, row)])], s.relies x (leftToDefault t cols []))
    | none, _ :: _ => do
      let new ← mapV (Scope.rowOf t x.defaults cols) rows
      .ok ([.dml t (.insert (new.map fun r => (sourceWith joined.length (.singleRow ⟨[], false, []⟩) joined, r)))], s.relies x (leftToDefault t cols rows))
    | _, _ => refuse (.inconsistent "ResolvedInsertStmtProto" "neither rows nor a query, or both")
  | .update t _ cond items source => do
    let (t, x) ← s.targetOf t
    let sets ← setsOf t x.defaults items
    let s := s.relies x (assignedDefault items)
    let single : Option Scan := if joined.isEmpty then none else some (.singleRow ⟨[], false, []⟩)
    match source.or single with
    | none => .ok (t.changed (.update cond (t.cols.map fun c => (sets.find? (·.1 == c)).map (·.2))), s)
    | some q =>
      let row := newRow t sets fun c => .col c false
      let q := sourceWith joined.length q joined
      .ok (t.changed (if source.isSome then .merge q cond [⟨.both, trueExpr, some row⟩] else .merge q trueExpr [⟨.both, cond, some row⟩]), s)
  | .delete t _ cond => do
    let (t, _) ← s.targetOf t
    if joined.isEmpty then .ok ([.dml t (.delete cond)], s)
    else .ok ([.dml t (.merge (sourceWith joined.length (.singleRow ⟨[], false, []⟩) joined) trueExpr [⟨.both, cond, none⟩])], s)
  | .merge t _ source on clauses => do
    let (t, x) ← s.targetOf t
    let cs ← mapV (Scope.clauseOf t x.defaults) clauses
    let used := clauses.flatMap fun (_, _, action, cols, row, items) => if action = "INSERT" then leftToDefault t cols row.toList else assignedDefault items
    .ok (t.changed (.merge (sourceWith joined.length source joined) on cs), s.relies x used.eraseDups)
  | .truncate t => do
    let (t, _) ← s.targetOf t
    .ok ([.dml t .truncate], s)
  | .create c => if s.idle c then { s with copied := s.copied ++ c.source?.toList }.passOver "CREATE TABLE" c.name [idleText c.name c.named] "TABLE" true else if s.opens c then s.beginOf place c else (s.createOf c).map fun x => (x.1, { x.2 with
      notes := x.2.notes ++ (viewNotes c ++ expiryNotes c) ++ rangeNotes c ++ describedNotes place c ++ x.1.flatMap s.unlikeNotes
      keys := s.madeKeys c
      given := s.given.filter (· != pathName c.1.1.2.1)
      wrote := if s.given.contains (pathName c.1.1.2.1) then pathName c.1.1.2.1 :: s.wrote else []
      objects := s.shown c
      kinds := x.2.kinds ++ if c.view then [(c.name, "VIEW")] else if c.name = s.target then [] else [(c.name, "TABLE")] })
  | .function f => s.functionOf f
  | .drop object quiet path mode =>
    let name := pathName path
    if let some kind := rowless.lookup object then s.dropObject kind name (quiet.getD false) ((RawStmt.drop object quiet path mode).passedNotes s place)
    else if object ≠ "TABLE" then notCovered "DROP" object ("TABLE, VIEW, EXTERNAL TABLE or MODEL" ++ groundOf ("DROP " ++ object))
    else if let some (a, b) := s.objectOf name then notCovered "DROP TABLE" a b
    else if name.toList.contains '.' && (Analyzer.nameParts? name).isNone then
      notCovered "DROP TABLE" ("the name " ++ name ++ ", which does not say the project and the dataset") "a name project.dataset.table, or that of a temporary table"
    else do
      let _ ← s.unended "DROP TABLE" name
      .ok ([.drop name (quiet.getD false)], { s.without name with keys := (name, .fresh) :: s.keys, kinds := s.kinds ++ [(name, "TABLE")] })
  | .assert e d =>
    let n := if d = some guessNote then guessColumn else holdsColumn
    let c : Col := ⟨0, "$query", n, e.type⟩
    .ok ([.assert ⟨[(n, c)], .project ⟨[c], false, []⟩ [(c, e)] (.singleRow ⟨[], false, []⟩), false⟩], s)
  | .access true _ => notCovered "REVOKE" revokeReason "GRANT"
  | .access false (roles, object, path, who) =>
    let what := "GRANT"
    let kind := (" ".intercalate object).map Char.toUpper
    if let some r := grantRefusal kind roles then notCovered what r.1 r.2
    else if !who.all Kept.isConstant then notCovered what "a user that is computed" "constants"
    else s.passOver what (pathName path) ((RawStmt.access false (roles, object, path, who)).passedNotes s place) kind false
  | .alter view (path, actions, quiet) =>
    if actions.all (·.only?.isSome) then s.setOptions place view (pathName path) actions (quiet.getD false)
    else if view then notCovered "ALTER VIEW" "a change of a column" "SET OPTIONS"
    else if quiet.getD false && actions.any (·.adjusts) then notCovered "ALTER TABLE" quietly.1 quietly.2
    else (s.alterOf place (pathName path) (quiet.getD false) actions).map fun r =>
      (r.1, { r.2 with notes := r.2.notes ++ (RawStmt.alter view (path, actions, quiet)).passedNotes s place })
  | .options path os quiet => s.setOptions place false (pathName path) [.options os] (quiet.getD false)
  | .index x => match x.sort with
    | none => notCovered (x.verb ++ " INDEX") "an index that is neither a SEARCH INDEX, a VECTOR INDEX nor an AI INDEX" "one of these"
    | some _ => s.passOver x.said (pathName x.table) ((RawStmt.index x).passedNotes s place) "TABLE" false
  | .unstored (.files c) => s.filesOf c
  | .unstored (.model c) => s.modelOf c
  | .aside x => s.asideOf x

/-- A CREATE VIEW is never passed over: neither of the two readings of CREATE TABLE IF NOT EXISTS applies to it (`Scope.idle_view`, `Scope.opens_view`). -/
theorem RawStmt.create_view {s : Scope} {place : Option String} {joined : List (Col × String)} {c : RawTable} (hv : c.view = true) :
    (RawStmt.create c).commands s place joined = (s.createOf c).map fun x => (x.1, { x.2 with
      notes := x.2.notes ++ (viewNotes c ++ expiryNotes c) ++ rangeNotes c ++ describedNotes place c ++ x.1.flatMap s.unlikeNotes
      keys := s.madeKeys c
      given := s.given.filter (· != pathName c.1.1.2.1)
      wrote := if s.given.contains (pathName c.1.1.2.1) then pathName c.1.1.2.1 :: s.wrote else []
      objects := s.shown c
      kinds := x.2.kinds ++ if c.view then [(c.name, "VIEW")] else if c.name = s.target then [] else [(c.name, "TABLE")] }) := by
  have h1 : ¬ s.idle c = true := fun h => by rw [Scope.idle_view h] at hv; cases hv
  have h2 : ¬ s.opens c = true := fun h => by rw [Scope.opens_view h] at hv; cases hv
  exact (ite_eq_right h1).trans (ite_eq_right h2)

/-- Without its description an ASSERT leaves the same behind it, and every other statement is the same. -/
theorem told_commands {own : Bool} {st : RawStmt} {s : Scope} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope}
    (h : (st.told own).commands s place joined = .ok x) : ∃ cs, st.commands s place joined = .ok (cs, x.2) ∧ (x.1 = [] → cs = []) := by
  cases st with
  | assert e d => cases h; exact ⟨_, rfl, fun h => by cases h⟩
  | _ => exact ⟨x.1, h, id⟩

/-! ## Variables -/

/-- One row for every input: no FROM, an aggregation without GROUP BY, or one of these joined with tables of variables. -/
def Scope.oneRow (s : Scope) : Scan → Bool
  | .singleRow _ => true
  | .aggregate _ _ keys _ => keys.isEmpty
  | .project _ _ i => s.oneRow i
  | .join _ "INNER" l (.table _ n _ _) none _ => s.vars.any (·.table == n) && s.oneRow l
  | _ => false

/-- 意味: 式を 1 つずつ、別の射影で計算する走査。1 つの行の計算に、サブクエリを 2 つ並べないためのもの。 -/
def layered (i : Scan) (cs : List (Col × Expr)) : Scan :=
  (cs.foldl (fun (x : List Col × Scan) c => (x.1 ++ [c.1], .project ⟨x.1 ++ [c.1], false, []⟩ [c] x.2)) ([], i)).2

/-- 意味: 式が、フィールドを並べて書いた STRUCT か、STRUCT の定数なら、そのフィールドごとの式。 -/
def structFields : Expr → Option (List Expr)
  | .makeStruct _ as => some as
  | .lit (.struct fs) (.struct ls) _ _ => if fs.length = ls.length then some (List.zipWith (fun f l => .lit f.2 l false 0) fs ls) else none
  | _ => none

/-- 意味: 式が、`(SELECT AS STRUCT …)` の形の、いつもちょうど 1 行を渡すサブクエリであること。値は NULL の STRUCT にならない。 -/
def Scope.oneStruct (s : Scope) : Expr → Bool
  | .subquery _ "SCALAR" [] none (.project h [(c, .makeStruct ..)] i) => h.all == [c] && s.oneRow i
  | _ => false

/-- A subquery is computed once and its fields are taken from the one value: two fields that show the same drawn value stay equal.

意味: `SELECT (e)` を、STRUCT の `e` のフィールドを 1 列ずつ出力する問い合わせに直す。`e` がサブクエリなら、1 回だけ計算し、その値からフィールドを取り出す。 -/
def Scope.fieldsQuery (s : Scope) (q : Stmt) : V Stmt :=
  let out (c : Col) (as : List Expr) (i : Scan) : Stmt :=
    let cols := as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col)
    ⟨cols.map fun x => (x.name, x), .project ⟨cols, false, []⟩ (cols.zip as) i, false⟩
  match q.output, q.scan with
  | [(_, c)], .project _ [(c', e)] i =>
    if c ≠ c' then refuse (.inconsistent "ResolvedProjectScanProto" "the output is not the computed column")
    else match structFields e, s.oneStruct e, c.type with
      | some as, _, _ => .ok (out c as i)
      | none, true, .struct fs => .ok (out c (fs.zipIdx.map fun (f, k) => .getField f.2 (.col c false) k) q.scan)
      | _, _, _ => notCovered "SET" "several variables from a STRUCT that can be NULL" "STRUCT(…), (…, …), or (SELECT AS STRUCT …) that always gives one row"
  | _, _ => notCovered "SET" "several variables from an expression of this form" "STRUCT(…), (…, …), or (SELECT AS STRUCT …) that always gives one row"

/-- 意味: `SELECT (問い合わせ)` だけの問い合わせの、かっこの中の走査。ほかの形では「なし」。 -/
def Stmt.inside? (q : Stmt) : Option Scan :=
  match q.output, q.scan with
  | [(_, c)], .project h [(c', .subquery _ "SCALAR" [] none s)] (.singleRow _) => if c = c' ∧ h.ids = [c.id] then some s else none
  | _, _ => none

/-- No name of a column is trusted for this: only the place in the table counts.

意味: 走査 `s` が、`p` のテーブルを読み、その場所の列だけを渡すこと。 -/
def Scan.isHeld (s : Scan) (p : Held) : Bool :=
  let shows (h g : Head) (n : String) (is : List Nat) : Bool :=
    n == p.table && (g.at is).all (· < p.width) && (match h.ids with
      | [i] => (g.ids.zip (g.at is)).lookup i == some p.k
      | _ => false)
  match s with
  | .project h [] (.table g n _ is) => shows h g n is
  | .table g n _ is => shows g g n is
  | _ => false

/-- 意味: 問い合わせが、かっこの中の問い合わせのただ 1 つの行の値を返すだけのものであること。`p` があれば、かっこの中は、その場所を読むだけのものであること。 -/
def Stmt.picks (q : Stmt) (p : Option Held) : Bool := q.inside?.any fun s => p.all s.isHeld

/-- 意味: `SET` で、型 `a` の値を型 `t` の変数に入れるときに、暗黙に行われる変換があること。公式の変換の表の「Coerce to」の欄による。 -/
def coerces (a t : Ty) : Bool := match a.sql?, t.sql? with
  | some .int64, some .numeric | some .int64, some .bignumeric | some .int64, some .float64 | some .numeric, some .bignumeric
  | some .numeric, some .float64 | some .bignumeric, some .float64 | some .date, some .datetime => true
  | _, _ => false

mutual
/-- 意味: STRUCT のフィールドの名前を除いた型。中の STRUCT と、配列の要素の STRUCT も同じ。 -/
def Ty.nameless : Ty → Ty
  | .struct fs => .struct (namelessFields fs)
  | .array t => .array t.nameless
  | t => t
/-- 意味: フィールドの並びから、名前を除いたもの。 -/
def namelessFields : List (String × Ty) → List (String × Ty)
  | [] => []
  | (_, t) :: fs => ("", t.nameless) :: namelessFields fs
end

/-- A computed STRUCT is put into a variable by the places of its fields: `STRUCT(v, 'x')` is taken for `STRUCT<a INT64, b STRING>`, and a field of another type is refused, also one that
alone would be coerced. The same holds inside a STRUCT and for the elements of an ARRAY, and where the names of the two are exchanged (all observed).

意味: 型 `a` と `t` が、STRUCT のフィールドの名前のほかは、同じ型であること。 -/
def alike (a t : Ty) : Bool := a.nameless == t.nameless

example : alike (.struct [("", .simple "INT64"), ("b", .simple "STRING")]) (.struct [("a", .simple "INT64"), ("b", .simple "STRING")]) = true ∧
    alike (.struct [("", .simple "INT64")]) (.struct [("a", .simple "NUMERIC")]) = false ∧
    alike (.array (.struct [("", .simple "INT64")])) (.array (.struct [("a", .simple "INT64")])) = true ∧
    alike (.array (.simple "INT64")) (.array (.simple "NUMERIC")) = false := by decide +kernel

/-- 意味: 問い合わせの列 `o` が、型を書かない `NULL` であること。解析器は、これに型 INT64 を与える。 -/
def Stmt.nullAt (q : Stmt) (o : Col) : Bool := match q.scan with
  | .project _ cs _ => (cs.find? (·.1 == o)).any fun c => match c.2 with
    | .lit (.simple "INT64") .null false _ => true
    | _ => false
  | _ => false

mutual
/-- **What a constant is coerced to.** A constant that is written without a type of its own takes the type of the variable where BigQuery was seen to accept it: a STRING as a date or
a time, a floating point number as a decimal number, an empty array as every array, and the fields of a STRUCT by their positions, whatever their names are.

意味: 型を書かない定数 `v`（解析器の与えた型は `a`）を、型 `t` の変数に入れられること。 -/
def Lit.adapts : Lit → Ty → Ty → Bool
  | .null, _, _ => true
  | .array [], .array _, .array _ => true
  | .struct vs, .struct fs, .struct gs => adaptsFields vs fs gs
  | _, a, t => a == t || coerces a t || match a.sql?, t.sql? with
    | some .string, some .date | some .string, some .datetime | some .string, some .time | some .string, some .timestamp
    | some .float64, some .numeric | some .float64, some .bignumeric => true
    | _, _ => false
/-- 意味: STRUCT のフィールドの値を、同じ場所のフィールドに入れられること。 -/
def adaptsFields : List Lit → List (String × Ty) → List (String × Ty) → Bool
  | [], [], [] => true
  | v :: vs, f :: fs, g :: gs => v.adapts f.2 g.2 && adaptsFields vs fs gs
  | _, _, _ => false
end

mutual
/-- **What an expression is coerced to.** A STRUCT that is written with its fields, `STRUCT(…)` or `(…, …)`, is coerced field by field, so a constant in it takes the type of its
field; the STRUCT that a subquery gives has to have the types of the fields already (both observed). `-(1.6)` is a computed value and no constant, unlike `-1.6`.

意味: 式 `e` を、型 `t` の変数の値として書けること。値の型が、STRUCT のフィールドの名前のほかは同じか、暗黙に変換されるか、型を書かない定数が合う（`Lit.adapts`）。フィールドを並べて書いた STRUCT では、名前に
よらず、同じ場所のフィールドのどれもが、そうであること。 -/
def Expr.assignable : Expr → Ty → Bool
  | .lit a v false _, t => a == t || coerces a t || v.adapts a t
  | .makeStruct a es, .struct gs => a == .struct gs || fieldsAssignable es gs
  | e, t => alike e.type t || coerces e.type t
/-- 意味: 並んだ式を、同じ場所のフィールドの値として書けること。 -/
def fieldsAssignable : List Expr → List (String × Ty) → Bool
  | [], [] => true
  | e :: es, g :: gs => e.assignable g.2 && fieldsAssignable es gs
  | _, _ => false
end

/-- 意味: 列 `o` の式を、型 `t` の変数の値として書けること（`SET x = 式`）。値の型が、STRUCT のフィールドの名前のほかは同じか（`alike`）、暗黙に変換されるか、計算した式が合う（`Expr.assignable`）。 -/
def Stmt.assignable (q : Stmt) (o : Col) (t : Ty) : Bool := alike o.type t || coerces o.type t || match q.scan with
  | .project _ cs _ => (cs.find? (·.1 == o)).any (·.2.assignable t)
  | _ => false

/-- 意味: 列 `o` の値を、解析器の変換を待たずに、型 `t` の変数に入れられること。STRUCT のフィールドは、名前によらず、順に入る（`alike`）。 -/
def Stmt.takes (q : Stmt) (o : Col) (t : Ty) : Bool := alike o.type t || q.nullAt o || coerces o.type t

/-- **The type before the CAST.** Flowtract asks for the value of a variable as `SELECT CAST(e AS T), (e)`: the CAST converts more than an assignment does, so the last column says
which type the expression has by itself. Nothing else of this column is used.

意味: `n` 個の値に、もう 1 列（変換する前の式）が続く問い合わせなら、その式を、どの値の型の変数にも入れられること（`Stmt.assignable`）を確かめて、その列を除いたもの。もう 1 列が無ければ、
そのまま。 -/
def Stmt.measured (n : Nat) (q : Stmt) : V Stmt :=
  if q.output.length ≠ n + 1 then .ok q
  else match q.output.getLast?, q.scan with
    | some (_, o), .project h cs i =>
      if ¬ (q.output.dropLast.all (fun x => q.assignable o x.2.type)) then
        notCovered "a variable or a parameter" ("the value of type " ++ o.type.show ++ " for the type " ++ ", ".intercalate ((q.output.dropLast.map (·.2.type.show)).eraseDups))
          "a value of the declared type, or of one that is coerced to it; otherwise an explicit CAST"
      else if h.all.getLast? = some o ∧ (cs.getLast?.map (·.1)) = some o ∧ o ∉ h.all.dropLast ∧ (q.output.dropLast.all fun x => x.2 != o) then
        .ok ⟨q.output.dropLast, .project ⟨h.all.dropLast, h.ordered, h.notes⟩ cs.dropLast i, q.asRead⟩
      else refuse (.inconsistent "ResolvedProjectScanProto" "the last column is not the computed one")
    | _, _ => refuse (.inconsistent "ResolvedProjectScanProto" "a query of values that is no projection")

/-- 題名: 変換する前の式の列が付いた問い合わせは、その式を、入れる先のどの変数の型の値としても書けるときだけ受け付ける

変数:
* `n` — 入れる先の変数の数
* `q` — 値の問い合わせ。最後の列は、CAST の無い式
* `q'` — 最後の列を除いたもの -/
theorem measured_assignable {n : Nat} {q q' : Stmt} (h : q.measured n = .ok q') (hn : q.output.length = n + 1) :
    ∃ x, q.output.getLast? = some x ∧ q'.output = q.output.dropLast ∧ ∀ y ∈ q'.output, q.assignable x.2 y.2.type = true := by
  unfold Stmt.measured at h
  rw [ite_eq_right (by simp [hn])] at h
  split at h
  · rename_i a o _ _ _ e _
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
        exact ⟨_, e, rfl, fun y hy => List.all_eq_true.1 (Classical.not_not.1 h1) y hy⟩
      · cases h
  · cases h

/-- 意味: 列 `o` の値を、型 `t` にした式。 -/
def Stmt.given (q : Stmt) (o : Col) (t : Ty) : Expr :=
  if o.type = t then .col o false else if q.nullAt o then nullOf t else .cast t (.col o false) false

/-- 意味: 問い合わせの出力の列に、変数の名前と型 `types` を付けて、変数のテーブル `tables` に入れる文にしたもの。変数を読む式は、この名前の列を読む。 -/
def assignOf (tables names : List String) (types : List Ty) (q : Stmt) : Assign :=
  let next := ((q.scan.head.all ++ q.output.map (·.2)).map (·.id)).foldl max 0 + 1
  { tables
    cols := (names.zip types).zipIdx.map fun ((n, t), k) => ⟨next + k, "$query", variableKey n, t⟩
    values := (q.output.zip types).map fun (o, t) => q.given o.2 t
    scan := match q.scan with
      | .project h cs (.singleRow g) => if h.all = cs.map (·.1) then layered (.singleRow g) cs else .project h cs (.singleRow g)
      | x => x }

/-- The table of a variable holds what a table can hold (`Core.Row.write`), where a FLOAT64 -0.0 becomes 0.0. A variable of BigQuery keeps the sign (observed for DECLARE, SET, a field of a
STRUCT, an element of an ARRAY and the row of a FOR), and `IEEE_DIVIDE(1, x)` or the text of `x` shows it. So no variable may hold a FLOAT64, at any depth.

意味: 変数のテーブルに入れると値が変わりうる型であること。FLOAT64（`-0` が `0` になるが、BigQuery の変数では符号が残る）を含む型と、
STRUCT のフィールドか配列の要素の中に配列がある型（その中の NULL の配列を、変数のテーブルは持てない）。 -/
def arrayInside (t : Ty) : Bool :=
  let plain (e : Ty) : Bool := e.sql?.all (·.storedAsIs)
  match t with
  | .array e => !plain e
  | _ => !plain t

/-- **Where the value of a variable stands.** A table has one type for good, so a name that a script declares once more with another type (a `FOR r` in each branch of an IF)
gets a table of its own, and the first one again where the type comes back.

意味: 型 `t` の変数 `n` の値を持つテーブルの名前。同じ名前で違う型の変数が前にあれば、名前の後に、`~` と、その数を付ける。

例: `DECLARE x INT64` の後に、別の `BEGIN … END` で `DECLARE x STRING` と書くと、順に `@0:x` と `@0:x~1`。 -/
def Scope.tableOf (s : Scope) (n : String) (t : Ty) : String :=
  let same := s.vars.filter fun v => variableKey v.name == variableKey n
  match same.find? (·.type = t) with
  | some v => v.table
  | none => s.varTable (if same.isEmpty then n else n ++ "~" ++ toString same.length)

/-- 意味: `vars` を宣言した後の変数。同じ名前と同じテーブルを持つ前の変数は、除く。 -/
def Scope.declaring (s : Scope) (vars : List ScopeVar) : List ScopeVar :=
  vars ++ s.vars.filter fun v => !vars.any fun w => w.table == v.table && variableKey w.name == variableKey v.name

/-- 意味: 2 つの変数が、同じテーブルを持つか。 -/
def sharesTable (vars : List ScopeVar) : Bool := !decide (vars.map fun v => v.table).Nodup

/-- **One name of a DECLARE.** No page says that `DECLARE a, b DEFAULT e` gives both names the same value: `e` may be computed once for each, at another time. So each name gets a statement of its own.

意味: 問い合わせ `q` の出力の列 `o` だけを計算する問い合わせ。射影が計算する列なら、ほかの列の計算は除く。 -/
def Stmt.only (q : Stmt) (o : String × Col) : Stmt := match q.scan with
  | .project h cs i => if cs.any (·.1 == o.2) then { q with output := [o], scan := .project { h with all := [o.2] } (cs.filter (·.1 == o.2)) i } else { q with output := [o] }
  | _ => { q with output := [o] }

/-- 意味: 変数に値を入れる文。宣言なら、変数を加える。すでにある変数では、値の型を変数の型にする。暗黙の変換が無い型は断る。
2 つの変数が同じテーブルを持つことになる宣言と、1 つの変数に 2 度値を入れる文も断る。
宣言では、名前 1 つに文が 1 つで、値は名前ごとに計算する（`Stmt.only`）。 -/
def Scope.setOf (s : Scope) (declared : Bool) (names : List String) (q : Stmt) : V (List Original × Scope) := do
  if q.output.length ≠ names.length then notCovered "SET" (toString names.length ++ " variables from " ++ toString q.output.length ++ " values") "one value for each"
  let types ← (if declared then .ok (q.output.map (·.2.type)) else mapV (fun (x : String × String × Col) => match s.var? x.1 with
    | none => notCovered "SET" ("the variable " ++ x.1) "a variable that was declared"
    | some v => if q.takes x.2.2 v.type then .ok v.type
      else notCovered "SET" ("the variable " ++ x.1 ++ " to a value of type " ++ x.2.2.type.show) "a value of the type of the variable, or of one that is coerced to it")
    (names.zip q.output) : V (List Ty))
  match types.find? fun t => t.sql?.isNone with
  | some t => notCovered "a variable" ("a variable of type " ++ t.show ++ ", whose values are not in the formal model") "a variable of another type"
  | none =>
  if types.any arrayInside then notCovered "a variable" "a FLOAT64, or an array inside a STRUCT" "other types, such as NUMERIC; the sign of a zero, or a NULL array there, would be lost"
  let vars := (names.zip types).map fun (n, t) => (⟨n, t, s.tableOf n t⟩ : ScopeVar)
  if sharesTable vars || (declared && sharesTable (s.declaring vars)) then
    notCovered (if declared then "DECLARE" else "SET") "two variables with one name, or a variable with the name that Flowtract gives to another one, which is declared twice with different types" "another name for the variable" else
  .ok (if declared then (vars.zip q.output).map fun (v, o) => .set (assignOf [v.table] [v.name] [v.type] (q.only o)) else [.set (assignOf (vars.map (·.table)) names types q)],
    if declared then { s with vars := s.declaring vars } else s)

/-- 意味: 問い合わせの答えだけを受け入れる。 -/
def RawStmt.asQuery : RawStmt → V Stmt
  | .query q => .ok q
  | _ => refuse (.inconsistent "local_service.AnalyzeResponse" "not a query")

/-- 意味: いま見えるテーブル `n` の、列の名前と型。スクリプトから見えないものは、宣言された依存先から来る。どちらでもなければ「なし」。 -/
def Scope.columns? (s : Scope) (n : String) : Option (List (String × Option Ty)) :=
  ((s.table? n).map fun t => t.cols.map fun c => (c.1, some c.2)).or (s.seen.lookup n)

/-- 意味: いま見えるテーブル `n` の、値の意味を持たない列の位置。スクリプトが作ったテーブルには無い。 -/
def Scope.blind (s : Scope) (n : String) : List Nat :=
  let cs := (s.columns? n).getD []
  (List.range cs.length).filter fun i => (cs[i]?).any (·.2.isNone)

/-- 意味: 文の答えの定数のうち、解析器が既定の UTC で計算したことが確かに正しいとは限らないものを、書かれた文字列の呼び出しにしたもの。関数を作る文では、呼び出しのときのタイムゾーンが
まだ分からないので、`SET @@time_zone` の後と同じにする。 -/
def Scope.placed (s : Scope) (sql : String) (m : Msg) : Msg := stated s.blind sql (s.zone.isSome || makesFunction m) m

/-- 意味: 答え `m` の関数の呼び出しを本体に置き換え、`SET @@time_zone` が決めたタイムゾーンを書き入れたもの。関数を作る文には、書き入れない。 -/
def Scope.zoned (s : Scope) (m : Msg) : Msg :=
  match s.zone with
  | none => inlined s.funs m
  | some z => if makesFunction m then inlined s.funs m else inZone z.msg (inlined s.funs m)

/-- 意味: 答えの、関数の呼び出しを本体に、変数を読む式をテーブルを読む式に、置き換えたもの。既定のタイムゾーンも書き入れる（`Scope.zoned`）。
`apart` と `fields` は、`Scope.withoutConstants` と同じ。 -/
def Scope.readable (s : Scope) (apart fields : Bool) (m : Msg) : Msg × List (Col × String) :=
  match s.zoned m with
  | .mk t [("resolved_statement", [.msg (.mk u [(arm, [.msg stmt])])])] =>
    let x := s.withoutConstants apart fields stmt
    (.mk t [("resolved_statement", [.msg (.mk u [(arm, [.msg x.1])])])], x.2)
  | m => (m, [])

/-- 意味: 変数の値を返す、引数の無い関数の呼び出し（`Fn.variable?`）。 -/
def ScopeVar.call (v : ScopeVar) : Msg := valueMsg (variablePrefix ++ v.table) (ty.write v.type)

/-- **The answer with its variables and its calls.**

意味: 答えの、スクリプトの関数の呼び出しを、名前の付いた関数の呼び出しとして残し、変数を読む式を、変数の値を返す関数の呼び出しとして書いたものと、残した呼び出しの定義。変数の
テーブルも、関数の本体も現れない。既定のタイムゾーンも書き入れる（`Scope.zoned` と同じ）。 -/
def Scope.withCalls (env : Env) (s : Scope) (m : Msg) : Msg × List CallSite :=
  let zone := if makesFunction m then none else s.zone
  let x := keptCalls s.funs zone (readsOnce env) m
  let zoned := match zone with
    | none => x.1
    | some z => inZone z.msg x.1
  ((swap (fun _ => false) (fun _ e => (s.constant? e).map (·.call)) zoned 0).1, x.2)

/-- 意味: `env` に、変数の値を返す関数と、残した呼び出しの関数を加えたもの。 -/
def Env.withVariables (env : Env) : Env :=
  { env with call := fun k n g => if (Fn.variable? ⟨n, g, false⟩).isSome || calledPrefix.toList.isPrefixOf n.toList then [] else env.call k n g }

/-- 意味: 文の答えを、書かれたことを失わずに読む。定数と関数の名前の書き方は、解析した文字列について確かめる。`how` は、結合の項目を計算し直す形で読むかどうかを決める
（`Script.Item.readAs`）。 -/
def Script.Item.rawBy (env how : Env) (s : Scope) (it : Script.Item) (m : Msg) : V (RawStmt × List (Col × String)) :=
  let p := s.placed it.sql m
  withReasons ((constantReasons it.sql p ++ foldedReasons it.sql p) ++ (nameReasons env.spelling it.sql m ++ timeReasons it.sql p))
    (((rawRule how).parse (s.readable it.kind.assigns it.kind.takesFields (unplaced p)).1).map (·, (s.readable it.kind.assigns it.kind.takesFields (unplaced p)).2))

/-- A name in SQL is a column before it is a variable, so such a column would be read in place of a variable that Flowtract made. A field of a STRUCT gets the name of the variable that is
written alone in it, and BigQuery gives a parameter there no name (observed), so what shows names (TO_JSON_STRING) would show another one.

意味: 答えの中に、Flowtract が作った変数（`openName` など、`Dynamic.isOwn` の名前）と紛れる名前の列か、STRUCT のフィールドがあること。 -/
def hidesFlag (m : Msg) : Bool :=
  let own : Option (List Val) → Bool
    | some [.str n] => Dynamic.isOwn (variableKey n)
    | _ => false
  tally (fun _ => false) (fun x => (x.type == "googlesql.ResolvedColumnProto" && own (x.get? "name")) || (x.type == "googlesql.StructFieldProto" && own (x.get? "field_name"))) m != 0

/-- The value of a column's default is computed by the statement that uses it, in the zone that holds there.

意味: 分かっている既定の値のうち、既定のタイムゾーンによりうるものを、分からないものにする。 -/
def Default.unzoned : Default → Default
  | .expr k v => if codeDepends k.msg || (literals k.msg).any (fun l => ((oneMsg l "value").bind (oneMsg · "type")).any fun t => (enumsIn t).contains "TYPE_TIMESTAMP") then
      .unknown "it can depend on the default time zone, which the script sets with SET @@time_zone" else .expr k v
  | d => d

/-- 意味: `SET @@time_zone` があったジョブで、テーブルの既定の値のうち、タイムゾーンによりうるものを、分からないものにする。 -/
def Scope.unzoned (s : Scope) : Scope :=
  if s.zone.isNone then s else { s with tables := s.tables.map fun t => { t with defaults := t.defaults.map Default.unzoned } }

theorem Scope.unzoned_vars (s : Scope) : s.unzoned.vars = s.vars := by unfold Scope.unzoned; split <;> rfl

/-- The answer keeps the value of a constant and not the types it went through: `DEFAULT CAST(TIMESTAMP '2020-01-01' AS STRING)` is a constant of the type STRING. Behind the
`SET` a statement that writes such a default is refused (`Scope.leftOpen?`).

意味: 列の既定の値のうち、`SET @@time_zone` より前に作られ、型の書かれた定数を持つものを、分からないものにする。途中で TIMESTAMP を通って、前のタイムゾーンで計算されたかもしれないからである。 -/
def Default.beforeZone : Default → Default
  | .expr k v => if (literals k.msg).any explicitType then
      .unknown "it has a constant with a type, computed before the script set the default time zone with SET @@time_zone" else .expr k v
  | d => d

/-- 意味: 既定のタイムゾーンが `z` に変わった後に見えるもの。 -/
def Scope.inZone (s : Scope) (z : ZoneSet) : Scope :=
  Scope.unzoned { s with zone := some z, unsettled := [], tables := s.tables.map fun t => { t with defaults := t.defaults.map Default.beforeZone } }

/-- Refused for now: there is no theorem that the statements behind it mean what is written. `ZoneSet.held` and its theorems stay for it; until then no statement
that is read has it, so on the path of the product they say nothing.

意味: 計算した値を既定のタイムゾーンにする文を断る理由。 -/
def zoneComputed : ReadRefusal := .value "script" "SET" "@@time_zone to a value that is not the name of a time zone written as a constant; Flowtract has no proof yet for a time zone that is computed"
  "SET @@time_zone = 'Asia/Tokyo' with the name written as a constant, or the time zone written in each function that needs it, as in DATE(ts, zone)"

/-- 意味: `SET @@time_zone` の後の文か関数で、既定のタイムゾーンによりうるまま残ったもの。`m` は、解析器の答え、`p` は、`Scope.placed` の答え。`STRUCT(…)` の中の定数は、`placed` が
書き換える前のものを見る。書き換えると、STRUCT の型の変換が途中で変えた値（日付への切り捨てなど）が失われるからである。無ければ「なし」。 -/
def Scope.leftOpen? (s : Scope) (sql : String) (m p : Msg) : Option String :=
  if s.zone.isNone then none
  else if !s.folded.isEmpty then some ("the function " ++ ", ".intercalate s.folded ++ ", whose body has a TIMESTAMP constant that names no time zone and stands inside an array, a STRUCT or a RANGE, so that the zone cannot be written into it")
  else if (literals (withoutOptions p)).any (literalDepends sql) then some "a TIMESTAMP constant without a time zone inside an array, a STRUCT or a RANGE, or written in several parts, or a constant that is converted by way of a TIMESTAMP"
  else if structDepends sql m then some "a constant inside STRUCT(…), in a statement that names a type STRUCT<…> and TIMESTAMP, so that the constant can have been converted by way of a TIMESTAMP"
  else if tally (fun _ => false) (fun x => x.type == "googlesql.ResolvedColumnDefaultValueProto" && (literals x).any (literalDepends sql)) m != 0 then
    some "a TIMESTAMP constant without a time zone in the default value of a column, which BigQuery reads in the time zone of the session: write the zone in it, as in '2024-01-15 03:00:00+09', and give the column a value in every INSERT after the SET, where Flowtract uses no default value of the type TIMESTAMP"
  else if !makesFunction p && leftOpen (s.zoned (unplaced p)) then
    some "a conversion of an array or a STRUCT with a TIMESTAMP in it, or a function for which it is not known how it uses the time zone"
  else none

/-- `placed` writes the value 'UTC' where the statement reads `@@time_zone` before any `SET`, and a call where it has some constants. What was written is asked
of the answer `m` itself, or the premise would go with it.

意味: 文と、解析器の答え `m` について、実行環境に確かめること。既定が UTC であることは、`SET @@time_zone` の後の文には無い。関数を作る文では、UTC で計算した定数が残るときだけある。関数の呼び出しでは、本体も見る。
文字列で書いた DATETIME についての前提は、`SET` があっても残る。`SET` がオプションの影響を消すとは、文書が述べていない。 -/
def Scope.environment (s : Scope) (sql : String) (m : Msg) : List String :=
  let p := s.placed sql m
  (if s.zone.isNone && (constantsDepend sql p || (!makesFunction p && (readsZone m || codeDepends (s.zoned (unplaced p))))) then [zonePremise]
    else if s.zone.isNone && writesStamp sql m then [stampPremise] else []) ++
    datetimeNotes sql m

/-- What a node notes of the views it may read (`Translate.zoneFault?`). It is nothing to confirm, and no report shows it.

意味: `underZone` の記録の初めの部分。 -/
def underZoneMark : String := "read under the time zone that the script set: "

/-- 意味: テーブルかビュー `t` を読む文が、`SET @@time_zone` の後で動くことの記録。 -/
def underZone (t : String) : String := underZoneMark ++ t

/-- 意味: 記録 `t` が `underZone` の形であること。 -/
def isUnderZone (t : String) : Bool := underZoneMark.toList.isPrefixOf t.toList

/-- 意味: 文の記録 `t` が、文ごとの前提として、ノードの名前とともに挙げるものであること。実行環境の全体についての前提（`environmentPremises`）は 1 回だけ別に挙げ、
`underZone` の記録は前提ではない。 -/
def toConfirm (t : String) : Bool := isPassed t || (!environmentPremises.contains t && !isUnderZone t)

/-- 意味: `SET @@time_zone` の後の文 `m` の値が、`SET` が無ければ、既定のタイムゾーンによりうること。`SET` が無いものとして見た文に、既定が UTC であるという前提が要るかで決める。 -/
def Scope.asksZone (s : Scope) (sql : String) (m : Msg) : Bool := s.zone.isSome && ({ s with zone := none }.environment sql m).contains zonePremise

/-- What a view shows is computed by the statement that reads it, so the zone that its own script set is not the zone of its query (`Translate.zoneFault?`).

意味: 値が既定のタイムゾーンによりうる文が、`SET @@time_zone` の後で動くことの記録。`underZone` の形で、テーブルの名前が無い。 -/
def zoneAsked : String := underZone ""

/-- 意味: 文 `m` が読むか書くテーブルについての、`underZone` の記録と、文の値がタイムゾーンによりうるなら `zoneAsked`。`SET @@time_zone` の前の文には無い。`blank` は、DEFAULT の無い
DECLARE であることで、そのとき値は NULL であり、タイムゾーンによらない。 -/
def Scope.underZones (s : Scope) (blank : Bool) (sql : String) (m : Msg) : List String :=
  if s.zone.isSome then ((tablesOf m).filterMap tableNamed).map underZone ++ (if !blank && s.asksZone sql m then [zoneAsked] else []) else []

/-- What the view depends on is not seen where the script is read, so the premise is written where the whole closure is known (`Translate.viewPremises`).

意味: テーブルかビュー `t` を読む文が、既定のタイムゾーンを変えたかもしれない処理の後で動くことの記録。`underZone` の形なので、前提には挙がらない。 -/
def behindOutside (t : String) : String := underZone ("(outside processing) " ++ t)

/-- 意味: 契約の述べる処理 `whats` の後の文について、処理が既定のタイムゾーンを変えないことの前提。`place` は、文の場所。 -/
def zoneKeptNote (place : Option String) (whats : List String) : String :=
  "This outside processing runs before a statement whose value can depend on the default time zone: [" ++ ", ".intercalate whats ++ "]. Confirm outside that none of it sets @@time_zone. " ++
    place.elim "Flowtract wrote the statement." fun p => "The statement is at " ++ p ++ "."

/-- 意味: 既定の値が、`SET @@time_zone` があれば分からないものになること（`Default.unzoned`、`Default.beforeZone`）。 -/
def Default.mayMove (d : Default) : Bool := match d with
  | .expr .. => match d.beforeZone.unzoned with
    | .unknown _ => true
    | _ => false
  | _ => false

/-- 意味: 文が使う、列の既定の値。INSERT が値を与えない列と、DEFAULT と書かれた列のもの。 -/
def RawStmt.takes (s : Scope) (r : RawStmt) : List Default :=
  let of' (t : RawTarget) (cols : Target → List String) : List Default := match s.targetOf t with
    | .ok (t, x) => (((x.cols.map (·.1)).zip x.defaults).filter fun c => (cols t).contains c.1).map (·.2)
    | .error _ => []
  match r with
  | .insert t _ cols _ _ rows _ => of' t fun t => leftToDefault t cols rows
  | .update t _ _ items _ => of' t fun _ => assignedDefault items
  | .merge t _ _ _ clauses => of' t fun t => clauses.flatMap fun (_, _, action, cols, row, items) => if action = "INSERT" then leftToDefault t cols row.toList else assignedDefault items
  | _ => []

/-- An unknown text of EXECUTE IMMEDIATE can set `@@time_zone` for the statements after it (observed 2026-12-26). The contracts say nothing of it. The default value of a column is
computed by the statement that uses it, in the zone that holds there, though nothing of it is written in that statement.

意味: 契約の述べる処理（`Scope.unsettled`）の後の文 `m` の値が、既定のタイムゾーンによりうるとき（`zonePremises` のどちらかが要るとき）、`zoneKeptNote`。値には、文が使う列の既定の値（`uses`）も入る。処理の後の文が読むか書く
テーブルには、`behindOutside` の記録を残す。 -/
def Scope.zoneKept (s : Scope) (blank : Bool) (place : Option String) (sql : String) (m : Msg) (uses : List Default) : List String :=
  if s.unsettled.isEmpty then [] else
    (if !blank && (zonePremises.any ({ s with zone := none }.environment sql m).contains || uses.any Default.mayMove) then [zoneKeptNote place s.unsettled.eraseDups] else []) ++
      ((tablesOf m).filterMap tableNamed).map behindOutside

/-- 意味: `ROLLBACK` で元に戻すテーブル `ts` の、いまの列と、行を控えるテーブル。どれも、文が書いてよいテーブルとして見えなければならない。 -/
def Scope.toUndo (s : Scope) (ts : List String) : V (List Saved) := do
  let ss ← mapV (fun (x : String × Nat) => match s.table? x.1 with
    | none => notCovered "ROLLBACK" ("a transaction that writes " ++ x.1) "the table of the pipeline, or a table made before in the script, by the name under which it was made"
    | some t =>
      if t.cols.any (·.2.sql?.isNone) then notCovered "ROLLBACK" ("a transaction that writes " ++ x.1 ++ ", which has a column of a type without values in the formal model") "a table without such a column"
      else .ok ⟨⟨t.name, (List.range t.cols.length).map t.col, []⟩, t.name != s.target && (Analyzer.nameParts? t.name).isNone, Saved.nameAt x.2⟩) ts.zipIdx
  if Saved.fineB ss then .ok ss else refuse (.inconsistent "script" "the tables that ROLLBACK puts back")

/-- 意味: スクリプトから見えるテーブル `n` の、列の名前。見えなければ「なし」。 -/
def Scope.columnNames (s : Scope) (n : String) : Option (List String) := (s.table? n).map fun t => t.cols.map (·.1)

/-- What is known of the tables behind a ROLLBACK is what was known before it, so the columns must not have changed since BEGIN.

意味: 元に戻すテーブル `ss` の列の名前が、どれも、いま見えるものであること。 -/
def Scope.asSaved (s : Scope) (ss : List Saved) : Bool := ss.all fun x => decide (s.columnNames x.target.name = some (x.target.cols.map (·.name)))

/-- 意味: `ROLLBACK` のとき、テーブル `ss` を元に戻す文。列が BEGIN の時と違うテーブルがあれば断る（`Scope.asSaved`）。 -/
def Scope.backs (s : Scope) (ss : List Saved) : V (List Original) :=
  if s.asSaved ss then .ok (ss.map fun x => .other x.back)
  else notCovered "ROLLBACK" "a transaction that makes a table anew with other columns" "a transaction that leaves the columns of the tables it changes as they are"

/-- 意味: 文の後の、元に戻すテーブル。トランザクションの始まりと終わりだけが変える。 -/
def Script.Item.undoing (s : Scope) (it : Script.Item) : Option (List Saved) := match it.kind with
  | .transaction true (some ts) => (s.toUndo ts).toOption
  | .transaction .. => none
  | _ => s.undoing

/-- 意味: `n` 回繰り返す FOR の問い合わせ `q` を読んだ後に見えるもの。`k` 回目の行を覚えておく。0 回なら、覚えておく行は無く、中の文を読んでいないことの記録を加える。行がすべて書かれた定数で、ちょうど `n` 行でなければ断る。 -/
def Scope.await (s : Scope) (k n : Nat) (q : Stmt) : V Scope :=
  match q.rounds with
  | none => refuse (.value "script" "FOR" "a query whose rows the analyzer does not give as constants" "SELECT * or names FROM UNNEST([…]) AS a over constants, or over STRUCTs of them with names, or FROM UNNEST(GENERATE_ARRAY(…)) AS a over whole numbers, with WITH OFFSET AS o ORDER BY o, ascending, unless there is one row at most")
  | some rs =>
    if rs.length ≠ n then refuse (.inconsistent "script" "a FOR that is written with another number of rounds than its query has rows")
    else if n ≠ 0 ∧ rs[k]? = none then refuse (.inconsistent "script" "a round of FOR without a row of its query")
    else .ok { s with awaited := rs[k]?, notes := s.notes ++ if n = 0 then [unturnedNote] else [] }

/-! ## Default values where they are declared -/

/-- 意味: 既定の値について、それを決める文が確かめること。`c` は、列に書いてよい値への変換、`needed` は、NULL を許さないこと。 -/
structure DefaultRule where
  c : Core.Conv
  needed : Bool
  deriving DecidableEq

/-- 意味: 型が `t` で制限が `l` の列の既定の値が、守らなければならないこと。NOT NULL の列と配列の列では、NULL であってはならない。 -/
def Limit.ofDefault (l : Limit) (t : Ty) : DefaultRule :=
  ⟨match l.inside, l.digits, l.length with
    | some c, _, _ => c
    | none, some (p, s), _ => .limited (.digits (t == .simple "BIGNUMERIC")) (l.even == some true) p.toNat (s.getD 0).toNat
    | none, none, some n => .limited (if t == .simple "BYTES" then .octets else .chars) false n 0
    | none, none, none => .keep,
   l.required || match t with
    | .array _ => true
    | _ => false⟩

mutual
/-- 意味: 型 `t` の定数 `l` の中に、どの深さにも、NULL の配列も、NULL の要素を持つ配列も無いこと。 -/
def Lit.whole : Ty → Lit → Bool
  | .array _, .null => false
  | _, .null => true
  | .array t, .array ls => Lit.wholeElems t ls
  | .struct fs, .struct ls => Lit.wholeFields fs ls
  | _, .array _ | _, .struct _ => false
  | _, _ => true
def Lit.wholeElems : Ty → List Lit → Bool
  | _, [] => true
  | _, .null :: _ => false
  | t, l :: ls => l.whole t && Lit.wholeElems t ls
def Lit.wholeFields : List (String × Ty) → List Lit → Bool
  | _, [] => true
  | [], _ :: _ => false
  | f :: fs, l :: ls => l.whole f.2 && Lit.wholeFields fs ls
end

/-- 意味: 型 `a` の値を、書かれた変換が無くても、型 `t` の値として使えること（公式文書の "Conversion rules" の表の、coercion の欄）。 -/
def coerced (a t : Ty) : Bool :=
  a == t || [("INT64", "NUMERIC"), ("INT64", "BIGNUMERIC"), ("INT64", "DOUBLE"), ("NUMERIC", "BIGNUMERIC"), ("NUMERIC", "DOUBLE"), ("BIGNUMERIC", "DOUBLE"),
    ("DATE", "DATETIME")].any fun x => a == .simple x.1 && t == .simple x.2

/-- 意味: 既定の値に書ける、引数の無い関数。呼び出すたびに新しい値を返し、NULL を返さず、失敗しない。現在の時刻の関数は、読み取りが置き換えた名前（`writtenNames`）で挙げる。 -/
def freshDefaults : List String := ["GoogleSQL:rand", "GoogleSQL:generate_uuid"] ++ writtenNames.map (·.2)

/-- **BigQuery accepts only the forms its page on default values lists**: a constant, CURRENT_DATE, CURRENT_DATETIME, CURRENT_TIME, CURRENT_TIMESTAMP, GENERATE_UUID, RAND,
SESSION_USER and ST_GEOGPOINT, and a STRUCT or an ARRAY of these. An operator or another function is refused at every run ("Found unsupported function call", observed
2026-12-26), and so are a NULL array and an array with a NULL element. The analyzer computes the cast of a constant, so a cast in its answer is one of a function, or one that
fails. The page lists no cast. Accepted are the ones BigQuery adds by itself (`coerced`), written or not, and the cast of a constant to a length or a precision, which stays a call
here because it can fail (both observed 2026-12-26).

意味: 式 `e` が、既定の値として書ける形であること。定数か、公式文書が挙げる関数か、それらの STRUCT か配列で、NULL の配列も、NULL の要素を持つ配列も書かれていない。`k` は、見る深さ。 -/
def Expr.declarable : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .lit t l _ _ => l.whole t
  | k + 1, .cast t a false => coerced a.type t && a.declarable k
  | k + 1, .makeStruct _ es => es.all (·.declarable k)
  | k + 1, .call f _ es => !f.safe &&
    if f.name = typeDigitsName ∨ f.name = typeLengthName then es.all fun
      | .lit .. | .cast _ (.lit ..) false => true
      | _ => false
    else    if f.name = "GoogleSQL:$make_array" then es.all fun e => e.declarable k && match e with
      | .lit _ .null _ _ => false
      | _ => true
    else if f.name = "GoogleSQL:st_geogpoint" then es.all fun
      | .lit .. | .cast _ (.lit ..) false => true
      | _ => false
    else es.isEmpty && ("GoogleSQL:session_user" :: freshDefaults).contains f.name
  | _, _ => false

/-- 意味: 式 `e` が、制限の無い列の既定の値として、計算するまでもなく失敗しないこと（`settled_fine`）。定数か、引数の無い関数（`freshDefaults`）の呼び出しである。
`needed` なら、NULL でない定数だけ。 -/
def Expr.settled (needed : Bool) : Expr → Bool
  | .lit _ .null _ _ => !needed
  | .lit t l _ _ => l.whole t && l.value?.isSome
  | .call f _ [] => !needed && !f.safe && freshDefaults.contains f.name
  | _ => false

/-- 意味: 既定の値を、名前が `default value` の欄 1 つの STRUCT に入れて確かめるときの、その型。 -/
def heldType (t : Ty) : Ty := .struct [("default value", t)]

/-- 意味: 既定の値を入れた STRUCT に当てはめる制限。 -/
def DefaultRule.conv (r : DefaultRule) : Core.Conv := .struct (if r.needed then .needed "default value" r.c .empty else .field "default value" r.c .empty)

/-- 意味: 既定の値の式 `e` が、守らなければならないことを満たさなければ失敗する式。 -/
def DefaultRule.checked (r : DefaultRule) (t : Ty) (e : Expr) : Expr :=
  ({ inside := some r.conv } : Limit).rounded (heldType t) (.makeStruct (heldType t) [e])

/-- 意味: 列 `name` の既定の値の式 `e` を 1 回計算し、結果を捨てる問い合わせ。 -/
def tried (name : String) (e : Expr) : Command :=
  let c : Col := ⟨1, "$query", name, e.type⟩
  .query false ⟨[(name, c)], .project ⟨[c], false, []⟩ [(c, e)] (.singleRow ⟨[], false, []⟩), false⟩

/-- **BigQuery computes a default value where it is declared** and refuses the statement if the value does not fit the column: the page on default
values says so of a length, a precision and a NULL for a column with NOT NULL, and of a NULL array. The failure is part of the run. The value of a function is another one
at every call, so it is asked of every value the function can have. That is more than BigQuery asks of GENERATE_UUID, which it accepted for STRING(3) (observed 2026-12-26).

意味: 型が `t` で制限が `l` の列 `name` の既定の値を決める文が、行を書かなくても計算すること。確かめるものが無ければ、何も無い。書けない形の式と、読めない式は断る。 -/
def checkDefault (name : String) (t : Ty) (l : Limit) : Default → V (List Command)
  | .none => .ok []
  | .unknown why => notCovered "the default value" ("of " ++ name ++ ": " ++ why) defaultForms
  | .expr _ v =>
    let r := l.ofDefault t
    if v.type != t then notCovered "the default value" ("of " ++ name ++ ": it has another type than the column") "a default value of the type of the column"
    else if !v.declarable shapeDepth then notCovered "the default value" ("of " ++ name ++ ", in a form that BigQuery refuses at every run") defaultForms
    else if r.c = .keep && v.settled r.needed then .ok []
    else if typedOf (limitsFn (heldType t) r.conv) = some (.lib (.nested (.convert r.conv))) then .ok [tried name (r.checked t v)]
    else notCovered "the default value" ("of " ++ name ++ ", of the type " ++ t.show ++ ", which is computed where it is declared") "a constant, or a type with a meaning"
where
  defaultForms : String := "a constant, CURRENT_DATE, CURRENT_DATETIME, CURRENT_TIME, CURRENT_TIMESTAMP, GENERATE_UUID, RAND, SESSION_USER or ST_GEOGPOINT, or a STRUCT or an ARRAY of these, without a NULL array, an array with a NULL element, and a CAST of a function that is not one from DATE to DATETIME"

/-- 意味: 文が決める既定の値と、その列の名前、型、制限。`before` は、文の前に見えるもの。ALTER では、操作の前に、同じ文のそれまでの操作がした後の制限。BigQuery は、操作を書かれた順に
見る。`DROP NOT NULL` の後の `SET DEFAULT NULL` は受け付け、逆の順は断る（2026-12-26 に観察した）。 -/
def RawStmt.defaults (before : Scope) : RawStmt → V (List (String × Ty × Limit × Default))
  | .create c => mapV (fun d => (columnLimit (roundingOf "default_rounding_mode" c.1.2.1) d).map fun l => (d.1, d.2.1, l, d.initial))
      (c.1.2.2.1.filter fun d => d.2.2.2.2.2.isSome)
  | .alter _ (path, actions, _) => match before.table? (pathName path) with
    | none => .ok []
    | some t => (mapV (fun (a, i) => match a with
        | .setDefault _ n d => ((actions.take i).foldlM (alterStep t.even) (t.altered, [])).map fun x =>
            (x.1.filter (sameName ·.name n)).map fun c => (n, c.type, c.limit, d.2)
        | _ => .ok []) actions.zipIdx).map List.flatten
  | _ => .ok []

/-- Only the forms that were tried in the condition of `WHEN NOT MATCHED BY SOURCE` (2026-12-28, once each): `IS NULL`, `IS NOT NULL`, and the two joined by OR.

意味: 条件が、列 `cs` のどれかが NULL かどうかだけを調べること。`IS NULL` か `IS NOT NULL` か、それらを `OR` でつないだもの。 -/
def Expr.nullOnly (cs : List ColId) : Expr → Bool
  | .call f _ as => if f.name = "GoogleSQL:$or" then !as.isEmpty && every as else (Expr.columnAlone? f as).any cs.contains && (f.name == "GoogleSQL:$is_null" || isNull as)
  | _ => false
where
  every : List Expr → Bool
    | [] => true
    | a :: as => a.nullOnly cs && every as
  isNull : List Expr → Bool
    | [.call g _ _] => g.name == "GoogleSQL:$is_null"
    | _ => false

/-- 意味: 文が決める既定の値を、文がその場で計算すること。`before` は、文の前に見えるもの。 -/
def RawStmt.checks (before : Scope) (r : RawStmt) : V (List Command) := do
  let css ← mapV (fun x => checkDefault x.1 x.2.1 x.2.2.1 x.2.2.2) (← r.defaults before)
  .ok css.flatten

/-- 意味: 「行を持つ問い合わせ `q` が無い」ことを、Flowtract が確かめる ASSERT。`q` は、宣言されたキーを破る行。 -/
def noneBreaks (q : Scan) : Command :=
  let c := Build.new 0 keyColumn Build.boolT
  .assert ⟨[(keyColumn, c)], .project ⟨[c], false, []⟩ [(c, .call (Build.fn "GoogleSQL:$not") Build.boolT [.subquery Build.boolT "EXISTS" [] none q])] (.singleRow ⟨[], false, []⟩), false⟩

/-- 意味: 列が `cols` のテーブルの列のうち、値の意味を持つものの、番号と、番号に `b` を足した識別子の列。 -/
def columnsFrom (b : Nat) (cols : List (String × Option Ty)) : List (Nat × Col) :=
  cols.zipIdx.filterMap fun k => (k.1.2.filter (·.sql?.isSome)).map fun t => (k.2, Build.new (b + k.2) k.1.1 t)

/-- 意味: 列が `cols` のテーブル `t` の、`ks` 番目の列が、主キーでないことを示す行。キーの列のどれかが無いか、値の意味を持たなければ「なし」。 -/
def keyBreaks (t : String) (cols : List (String × Option Ty)) (ks : List Nat) : Option Scan := do
  let xs := columnsFrom 1 cols; let ys := columnsFrom (1 + cols.length) cols
  let cs := xs.map (·.2); let ds := ys.map (·.2)
  let kc ← ks.mapM (xs.lookup ·); let kd ← ks.mapM (ys.lookup ·)
  some <| .filter ⟨cs, false, []⟩ (.table ⟨cs, false, []⟩ t "" (xs.map (·.1)))
    (.call (Build.fn "GoogleSQL:$or") Build.boolT (kc.map (fun c => .call (Build.fn "GoogleSQL:$is_null") Build.boolT [Build.at_ c]) ++
      [.subquery Build.boolT "EXISTS" (kc.map (·, false)) none
        (.limit ⟨ds, false, []⟩ (.filter ⟨ds, false, []⟩ (.table ⟨ds, false, []⟩ t "" (ys.map (·.1))) (sameKeys kd kc))
          (some (Build.num 1)) (some (Build.num 1)))]))
where sameKeys (ds cs : List Col) : Expr :=
  match (ds.zip cs).map fun x => Expr.call (Build.fn "GoogleSQL:$equal") Build.boolT [Build.at_ x.1, Build.out x.2] with
  | [e] => e
  | es => .call (Build.fn "GoogleSQL:$and") Build.boolT es

/-- 意味: 列が `cols` のテーブル `t` の行のうち、`ks` 番目の列がどれも NULL でなく、その値の組が、列が `pcols` のテーブル `p` のどの行の `ps` 番目の列にも無いもの。
2 つの列の数が違うか、列のどれかが無いか、値の意味を持たなければ「なし」。 -/
def refBreaks (t : String) (cols : List (String × Option Ty)) (ks : List Nat) (p : String) (pcols : List (String × Option Ty)) (ps : List Nat) : Option Scan := do
  guard (ks.length = ps.length)
  let xs := columnsFrom 1 cols; let ys := columnsFrom (1 + cols.length) pcols
  let cs := xs.map (·.2); let ds := ys.map (·.2)
  let kc ← ks.mapM (xs.lookup ·); let kd ← ps.mapM (ys.lookup ·)
  some <| .filter ⟨cs, false, []⟩ (.table ⟨cs, false, []⟩ t "" (xs.map (·.1)))
    (.call (Build.fn "GoogleSQL:$and") Build.boolT (kc.map (fun c => .call (Build.fn "GoogleSQL:$not") Build.boolT [.call (Build.fn "GoogleSQL:$is_null") Build.boolT [Build.at_ c]]) ++
      [.call (Build.fn "GoogleSQL:$not") Build.boolT [.subquery Build.boolT "EXISTS" (kc.map (·, false)) none
        (.filter ⟨ds, false, []⟩ (.table ⟨ds, false, []⟩ p "" (ys.map (·.1))) (keyBreaks.sameKeys kd kc))]]))

/-- 意味: 列が `cols` のテーブル `t` のどの行も。 -/
def anyRow (t : String) (cols : List (String × Option Ty)) : Scan :=
  let xs := columnsFrom 1 cols; let cs := xs.map (·.2)
  .table ⟨cs, false, []⟩ t "" (xs.map (·.1))

/-- 意味: 名前が `ks` の列の、列が `cols` のテーブルでの番号。どれかが見つからなければ「なし」。 -/
def keyPlaces (cols : List (String × Option Ty)) (ks : List String) : Option (List Nat) := ks.mapM fun c => cols.findIdx? fun x => sameColumn x.1 c

/-- **A declared key is an obligation for the rows that the pipeline writes itself.** BigQuery does not check the key and may rely on it from the statement on that declares it: for a later
statement of the script, and for others who read the table meanwhile. So it is asked after the statements that add or change rows, not only where a later statement reads the table.
Where a column of the key cannot be compared the check asks more, never less: no row at all.

意味: 名前が `n`、列が `cols` のテーブルのどの行も、キー `k` を破らないことを確かめる ASSERT。型の無い列は、値の意味を持たない。キーの列がテーブルに見つからないか、比べられなければ、行が 1 つも無いことを確かめる。外部キーの指すテーブルが見えなければ「なし」。 -/
def Scope.checkOf (s : Scope) (n : String) (cols : List (String × Option Ty)) (k : TableKey) : Option Command :=
  match k.refers with
  | none => some (noneBreaks (((keyPlaces cols k.columns).bind (keyBreaks n cols)).getD (anyRow n cols)))
  | some (p, ps) => (s.columns? p).map fun pcols =>
    noneBreaks (((keyPlaces cols k.columns).bind fun ks => (keyPlaces pcols ps).bind (refBreaks n cols ks p pcols)).getD (anyRow n cols))

/-- 意味: いま見えるテーブル `t` のどの行も、キー `k` を破らないことを確かめる ASSERT（`Scope.checkOf`）。 -/
def Scope.keyCheck (s : Scope) (t : ScopeTable) (k : TableKey) : Option Command := s.checkOf t.name (t.cols.map fun c => (c.1, some c.2)) k

/-- 意味: テーブル `t` に、名前が `ks` の列がすべて在ること。 -/
def ScopeTable.hasColumns (t : ScopeTable) (ks : List String) : Bool := ks.all fun k => t.cols.any fun c => sameColumn c.1 k

/-- **The keys that can stand on a table at this place of the script.** Besides those that the statements and the tables before them leave (`keysOf`), a key that another entry of the project can declare while the
script runs counts at every place, whatever the statements did to the table: they can have ended it, and the entry declares it again.

意味: いま見えるテーブル `t` に在るかもしれないキー。文と、最初の文の前から分かるもの（`keysOf`）と、ほかの要素が文のどの間にも宣言しうるもの（`Scope.anytime`）。後者は、キーの列がテーブルにそろっていなければ、宣言する文が失敗するので、数えない。 -/
def Scope.mayHave (s : Scope) (t : ScopeTable) : List TableKey :=
  keysOf s.known true t.name [] [] s.keys ++ s.anytime.filterMap fun x => if x.1 == t.name && t.hasColumns x.2.columns then some x.2 else none

/-- **Before the first statement.** What the last statement of the last run left was checked, and since then anything may have happened to the table a foreign key refers to: rows go away by age, another node or another
entry of the project changes it, somebody outside does. **A key is asked before a statement of this node reads its table, unless a listed premise covers it that the project itself does not contradict.** So every foreign key
is asked. A primary key is broken by no row that goes away; that nobody else wrote its table is the listed premise (`GoogleSql.earlierText`), which the project contradicts where another entry of it writes the table:
there it is asked too.

意味: 最初の文の前に確かめる ASSERT。前から在るテーブルの、在るかもしれない外部キーのどれもと、`others`（プロジェクトのほかの要素も書くテーブル）の主キーを、行が守ること。`read` は、文が読むだけのテーブルとその外部キーで、同じように確かめるもの。 -/
def Scope.firstChecks (s : Scope) (others : List String) (read : List (String × TableKey)) : List Command :=
  (s.tables.flatMap fun t => (s.mayHave t).eraseDups.filterMap fun k =>
    if k.refers.isSome || others.contains t.name then s.keyCheck t k else none) ++
  read.eraseDups.filterMap fun x => (s.columns? x.1).bind fun cols => s.checkOf x.1 cols x.2

/-- 意味: 文が変えるテーブル `u` が、列が `cols` のテーブルの全部の列を持ち、どの列の値にも意味があり、名前が `ks` の列の値が、書き込んでも変わらない型であること。 -/
def Target.holdsKey (u : Target) (cols : List (String × Option Ty)) (ks : List String) : Bool :=
  decide (u.cols.map (fun c => (c.name, some c.type)) = cols) && u.cols.all (·.type.sql?.isSome) && decide u.ids.Nodup &&
    ((keyPlaces cols ks).getD []).all fun i => (u.types[i]?).any (·.storedAsIs)

/-- **Rows that go away break no key of their own table.** Of the rows that keep a primary key or a foreign key, any part keeps it.

意味: 文が、テーブル `t` のキー `k` を破りえないこと。文は、`t` に書かないか、その行をいくつか消すだけか、`t` を空で作り、キーの指すテーブルを変えない。 -/
def Command.sparesKey (t : ScopeTable) (k : TableKey) : Command → Bool
  | .dml u d => (u.name != t.name || match d with
      | .truncate => true
      | .delete _ => u.holdsKey (t.cols.map fun c => (c.1, some c.2)) k.columns
      | _ => false) && k.refers.all (·.1 != u.name)
  | .create n .. | .drop n _ => n != t.name && k.refers.all (·.1 != n)
  | .empty n .. => k.refers.all (·.1 != n)
  | .set ns _ => !ns.contains t.name && k.refers.all (!ns.contains ·.1)
  | .assert _ | .query .. => true
  | .gated _ c => !(c.writes ++ c.dropped).contains t.name && k.refers.all (!(c.writes ++ c.dropped).contains ·.1)

/-- 意味: 文に付いた条件が成り立たないとき、文が、テーブル `t` のキー `k` を破りえないこと。行を変えない文も、いまの行を読んで書き戻す（`Unmoved`）。 -/
def Command.staysKey (s : Scope) (t : ScopeTable) (k : TableKey) : Command → Bool
  | .gated _ (.dml u _) => (u.name != t.name || u.holdsKey (t.cols.map fun c => (c.1, some c.2)) k.columns) &&
      k.refers.all fun r => r.1 != u.name || (s.columns? r.1).any (u.holdsKey · r.2)
  | .gated _ (.set ns _) => !ns.contains t.name && k.refers.all (!ns.contains ·.1)
  | .gated .. => true
  | c => c.sparesKey t k

/-- **One processing, several statements.** Outside processing that writes several tables has no state between them: its keys are asked when the last of its tables is written.

意味: テーブル `t` のキー `k` が、契約の述べる 1 つの処理の、書き終わっていない途中にあること。`t` か、キーの指すテーブルを、もう書いた。 -/
def Scope.pending (s : Scope) (t : ScopeTable) (k : TableKey) : Bool := !s.given.isEmpty && (s.wrote.contains t.name || k.refers.any (s.wrote.contains ·.1))

/-- 意味: `s'` で見えるテーブル `t` のキー `k` が、`s` でも、同じ列のテーブルの、在るかもしれないキーで、書き終わっていない途中になく、指すテーブルの列も同じこと。 -/
def Scope.carriesKey (s s' : Scope) (t : ScopeTable) (k : TableKey) : Bool :=
  s.tables.any (fun u => u.name == t.name && decide (u.cols = t.cols)) && (s.mayHave t).contains k && !s.pending t k &&
    k.refers.all fun r => decide (s.columns? r.1 = s'.columns? r.1)

/-- **The keys that a statement adds or can break are asked after it.** Every key is asked except where the statement cannot have broken it, so a new kind of statement asks too much and never too little.
`keysFollow` checks the whole of what was made of the statement once more, and `keys_stand` is what follows of every run.

意味: 文の後に見えるテーブルに在るかもしれないキーについて、行がそれを守ることを確かめる ASSERT。文の前から同じ形で在り、文が破りえないもの（`Command.sparesKey`）は、確かめない。
指すテーブルが見えなければ、確認は作れない。破りうる文は断る（`Scope.unseenRefs`）。`s` は文の前、`s'` は後に見えるもの、`cs` は文がすること。契約の述べる 1 つの処理がいくつかのテーブルを
書くなら、その代わりの文の最後のものの後に、まとめて確かめる（`Scope.pending`）。 -/
def Scope.keyChecks (s s' : Scope) (cs : List Command) : List Command :=
  s'.tables.flatMap fun t => (s'.mayHave t).eraseDups.filterMap fun k =>
    if s'.pending t k || (s.carriesKey s' t k && cs.all (·.sparesKey t k)) then none else s'.keyCheck t k

/-- **A key that cannot be asked is refused, not listed.** That the rows of a table the pipeline writes satisfy a key is an obligation of the pipeline, and no premise can stand for it.

意味: いま見えるテーブルの、在るかもしれない外部キーのうち、指すテーブルの列が見えないもの。テーブルと、指すテーブルの組。契約の述べる処理の途中にあるキー（`Scope.pending`）と、`spared` の答えが真のものは除く。 -/
def Scope.unseenRefs (s : Scope) (spared : ScopeTable → TableKey → Bool := fun _ _ => false) : List (String × String) :=
  s.tables.flatMap fun t => (s.mayHave t).eraseDups.filterMap fun k =>
    if s.pending t k || spared t k then none else k.refers.bind fun r => if (s.columns? r.1).isSome then none else some (t.name, r.1)

/-- 意味: `Scope.unseenRefs` の `x` のために断る文の、見つけたものと、代わりの書き方。 -/
def unseenRefText (x : String × String) : String × String :=
  ("a foreign key of " ++ x.1 ++ " to " ++ x.2 ++ ", a table that the statements cannot see there (it is no declared dependency of the node, or it is the table of the node before it is made), so that the rows they write cannot be checked against the key",
    x.2 ++ " among the declared dependencies of the node (Dataform: ref or dependencies; dbt: ref or a depends_on comment), so that it is built first; where it is the table of the node itself, write the rows after it is made; or no such key")

/-- A key that another entry of the project declares on a table that this script makes anew ends with the old table and is there again once that entry has run. The rows are those the script leaves, so
they are asked at its end.

意味: 最後の文の後に、ほかの要素が宣言するキー `late`（テーブルとの組）を、行が守ることを確かめる ASSERT。文のそれぞれの後に確かめたキーと、キーの列がテーブルに無いもの（宣言する文が失敗するので、キーは在りえない。`Translate.strayKeys` が挙げる）は除く。`s` は、最後の文の後に見えるもの。 -/
def Scope.lastChecks (s : Scope) (late : List (String × TableKey)) : List Command :=
  late.filterMap fun x => ((s.table? x.1).filter (·.hasColumns x.2.columns)).bind fun t => if (s.mayHave t).contains x.2 then none else s.keyCheck t x.2

/-- **Outside processing that changes only rows.** The rows that the contract gives take the place of the present ones by an INSERT, so everything that holds for a value written to the table (NOT NULL, a length, a
precision, how it is rounded) holds here, and nothing else of the table changes (`refilled_keeps`). The two commands belong to one statement: no key is asked between them.

意味: 契約の述べる処理が行だけを変えるテーブルへの、Flowtract の書いた INSERT `r` と、それを読んだ並び `cs` から、いまの行をすべて除いてから新しい行を入れる並びを作る。`columns` は、契約の関数の結果の列。
テーブルが、文の前の `s` に見えないか、テーブルのどれかの列が結果に無いなら断る。 -/
def Scope.refilled (s : Scope) (columns : List String) (r : RawStmt) (cs : V (List Command × Scope)) : V (List Command × Scope) :=
  match r with
  | .insert t .. =>
    if (s.table? t.2.1).isNone then
      notCovered "outside processing" ("a contract that says of " ++ t.2.1 ++ " that only its rows change (gives := .table), where the script does not see such a table") "gives := .newTable, if the processing makes the table and it is not a temporary one; a declared schema together with a statement of this node that changes the rows of the table too (INSERT and the like), if the table is there before the run and no node makes it"
    else cs.bind fun x => match x.1 with
      | [.dml t (.insert ss)] =>
        match (t.cols.map (·.name)).filter fun c => !columns.any (sameColumn c) with
        | [] => if ss.all fun y => y.1.only (· != t.name) then .ok ([.dml t .truncate, .dml t (.insert ss)], { x.2 with given := x.2.given.filter (· != t.name), wrote := t.name :: x.2.wrote }) else refuse (.inconsistent "script" "new rows that are read from the table they go into")
        | missing => notCovered "outside processing" ("a contract for the rows of " ++ t.name ++ " whose result has no column " ++ ", ".intercalate missing) "a result with every column of the table, under its name"
      | _ => refuse (.inconsistent "script" "a statement for the rows of a contract")
  | _ => refuse (.inconsistent "script" "a statement for the rows of a contract")

/-- 意味: 問い合わせ `q` の列が、変数 `names` と同じ数だけあり、順に、変数の型と同じ型であること。 -/
def Scope.sameTypes (s : Scope) (names : List String) (q : Stmt) : Bool :=
  q.output.length == names.length && (names.zip q.output).all fun x => (s.var? x.1).any (·.type == x.2.2.type)

/-- The page asks that "the INTO clause must contain values of the same type" ([PL] EXECUTE IMMEDIATE). BigQuery was seen to convert INT64 into FLOAT64 and to fail for the other pairs that were tried
(2026-12-28); which pairs it converts is not documented, so none is accepted.

意味: `INTO` の問い合わせの列の型が、変数の型と違うという理由。 -/
def castInText : ReadRefusal := .value "script" "EXECUTE IMMEDIATE" "INTO with a value of another type than the variable; the documentation asks for the same type"
  "a CAST to the type of the variable in the text of the query"

/-- 意味: スクリプトの文 1 つを、答えの読み方 `read` で読んだときの、文の並びと、次の文の前に見えるもの。`read` は、文と、ソースに結合する変数の
テーブルを返す。文に付く条件（`Script.Item.gate`）は、まだ付いていない（`Script.Item.behind`）。 -/
def Script.Item.steps (env : Env) (s : Scope) (it : Script.Item) (m : Msg) (read : Msg → V (RawStmt × List (Col × String))) : V (List Original × Scope) :=
  match it.kind with
  | .declare names false =>
    match outputColumns? m with
    | some cols =>
      let cols := cols.zipIdx.map fun (c, k) => (⟨k + 1, "$query", c.1, c.2⟩ : Col)
      s.setOf true names ⟨cols.map fun c => (c.name, c), .project ⟨cols, false, []⟩ (cols.map fun c => (c, nullOf c.type)) (.singleRow ⟨[], false, []⟩), false⟩
    | none => refuse (.inconsistent "local_service.AnalyzeResponse" "no type for a variable")
  | .passed unread => .ok ([], if unread then { s with notes := s.notes ++ [skippedNote] } else s)
  | .noted note made answered gives => .ok ([], { s with notes := s.notes ++ [note], procedures := s.procedures ++ made, answered := s.answered ++ answered, unsettled := s.unsettled ++ answered, given := s.given ++ gives, wrote := [] })
  | .tableFunction name => .ok ([], { s with functions := name :: s.functions, notes := s.notes ++ [tableFunctionNote name] })
  | .listed k n => do .ok ([], ← s.await k n (← (← read m).1.asQuery))
  | .transaction begins undone => do
    let os : List Original ← match begins, undone, s.undoing with
      | _, none, none => .ok []
      | true, some ts, none => (s.toUndo ts).map fun ss => ss.map fun x => .other x.save
      | false, some _, some ss => (s.backs ss).map (· ++ (s.keyChecks s (ss.map (·.back))).map .other)
      | _, _, _ => refuse (.inconsistent "script" "the beginning and the end of a transaction")
    .ok (os, { s with notes := s.notes ++ [transactionNote], within := if begins then some [] else none })
  | .zone (some z) => .ok ([], s.inZone (.named z))
  | .zone none => refuse zoneComputed
  | .statement _ => do
    let (r, joined) ← read m
    let x ← ((r.coded env s.target).told it.guesses).commands s it.place joined
    let cs ← (r.coded env s.target).checks s
    .ok ((cs ++ x.1 ++ s.keyChecks x.2 x.1).map .other, x.2)
  | .declare names true => do s.setOf true names (← (← (← read m).1.asQuery).measured names.length)
  | .set name => do s.setOf false [name] (← (← (← read m).1.asQuery).measured 1)
  | .fields names => do s.setOf false names (← s.fieldsQuery (← (← (← read m).1.asQuery).measured 1))
  | .into name place => do
    let q ← (← read m).1.asQuery
    if !s.sameTypes [name] q then refuse castInText
    else if q.picks place then s.setOf false [name] q else
      notCovered "EXECUTE IMMEDIATE" "INTO with a value of a type without values in the formal model, or a query that was read in another form than the one that was written" "a query whose columns have other types"
  | .refill columns => do
    let (r, joined) ← read m
    let x ← s.refilled columns r (r.commands s it.place joined)
    .ok ((x.1 ++ s.keyChecks x.2 x.1).map .other, x.2)
  | .fits names => do
    let q ← (← read m).1.asQuery
    if s.sameTypes names q then .ok ([], s) else refuse castInText

/-- 意味: 代入 `a` の変数のどれにも NULL を入れる代入。 -/
def Assign.blank (a : Assign) : Assign := ⟨a.tables, a.cols, a.cols.map (nullOf ·.type), .singleRow ⟨[], false, []⟩⟩

/-- 意味: 代入 `a` の変数が、どれも、同じ型の変数として、もう宣言してあること。繰り返しの中の DECLARE の 2 回目から後が、これに当たる。 -/
def Scope.holdsAll (s : Scope) (a : Assign) : Bool :=
  decide (a.tables.length = a.cols.length) && (a.tables.zip a.cols).all fun x => s.vars.any fun v => decide (v.table = x.1) && decide (v.type = x.2.type)

/-- 意味: 条件の変数 `f` の下の DECLARE がする代入 `a`。`valued` は、書かれた値があること。初めて宣言する変数は、条件が TRUE でなくても値が要るので、まず NULL になる。もう宣言してある
変数（`Scope.holdsAll`）は値を持つので、条件が TRUE のときだけ変える。 -/
def Scope.declaresUnder (s : Scope) (f : String) (valued : Bool) (a : Assign) : List Original :=
  if s.holdsAll a then [.setIf f a] else if valued then [.set a.blank, .setIf f a] else [.set a]

/-- **What a statement in a branch does.** Its condition stands in a variable. Where the variable is not TRUE, no part of the statement is computed and nothing is changed, so a
subquery reads no row there and nothing can fail.

意味: 文 `it` を読んだ、条件の付いていない並び `os` に、条件を付けたもの。条件の変数が TRUE でない実行では、どの部分も計算しない。DECLARE は、
`Scope.declaresUnder` のとおり。行わないことにできない文は断る。 -/
def Script.Item.behind (s : Scope) (it : Script.Item) (os : List Original) : V (List Original) :=
  match it.gate with
  | none => .ok os
  | some n => match s.var? n with
    | none => refuse (.inconsistent "script" "a condition without a value")
    | some v =>
      if v.type ≠ Build.boolT then refuse (.inconsistent "script" "a condition that is no BOOL")
      else if os.all (·.gates) = false then
        refuse (.value "script" "IF or CASE" "a statement that is run on some paths only and does more than change rows, set variables or check a condition" statementsBehind)
      else match it.kind with
        | .declare _ valued => .ok (os.flatMap fun
          | .set a => s.declaresUnder v.table valued a
          | o => [o.under v.table])
        | _ => .ok (os.map (·.under v.table))

/-- 意味: 文の並びから、行を変える文の前に置いた、落とす行の上の計算（`Target.beside`）を除いたもの。 -/
def withoutBeside (os : List Original) : List Original :=
  if os.any (fun | .other (.dml ..) => true | _ => false) then os.filter (!·.made) else os

/-- **The statement as it is written, with its variables.**

意味: 文 1 つを、変数を読む式と、スクリプトの関数の呼び出しを残したまま、読んだものと、その呼び出しの定義。定義の後ろには、見える関数の、書かれた定義（`ownedDefs`）が並ぶ。変数のテーブルも、関数の本体も、文の中には現れない。文に付く条件
は、まだ付いていない。`ROLLBACK` で終わるトランザクションの中では、元に戻さないテーブルを変える文を断る。`how` は、結合の項目を計算し直す形で読むかどうかを決める
（`Script.Item.readAs`）。 -/
def Script.Item.originalBy (env how : Env) (s : Scope) (it : Script.Item) (m : Msg) : V (List Original × List (String × FunDef)) := do
  let x ← it.steps env s m fun m => ((rawRule how.withVariables).parse (s.withCalls env (unplaced (s.placed it.sql m))).1).map (·, [])
  let ds ← mapV (·.definition env) (s.withCalls env (unplaced (s.placed it.sql m))).2
  let os := withoutBeside x.1
  if s.undoing.all (fun ss => os.all (·.undoable ss)) = false then
    notCovered "ROLLBACK" "a transaction with a statement that changes another table than the one its text names" "statements that change rows, and queries"
  .ok (os, ds ++ ownedDefs env s.funs)

/-- 意味: 見える変数の、テーブルの名前と型。 -/
def Scope.types (s : Scope) : List (String × Ty) := s.vars.map fun v => (v.table, v.type)

/-- 題名: 見えなくした変数があるとき、文が読める変数は、宣言された変数のうち、見えなくした名前でないものだけである

文を読んだ結果は、この型の並び（`Scope.rewritten`）で確かめる。

変数:
* `s` — 文の前に見えるもの
* `names` — 見えなくした変数の名前
* `n` — 変数のテーブルの名前
* `t` — その型
* `v` — 変数 -/
theorem visible_seen {s : Scope} {names : List String} {n : String} {t : Ty} (h : (typesOf (s.hiding names).types) n = some t) :
    ∃ v ∈ s.vars, v.table = n ∧ v.type = t ∧ variableKey v.name ∉ names := by
  obtain ⟨v, h1, h2⟩ := List.mem_map.1 (typesOf_mem h)
  cases h2
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h1
  exact ⟨v, h1, rfl, rfl, by simpa using h2⟩

/-- 意味: 式の深さと並びの長さの上限。これを超える文は、変数の検査が断る。 -/
def checkDepth : Nat := 1000000

/-- 意味: 文の並び `bs` が、変数と関数の呼び出しを残したままの文の並び `os` の、変数を読む所を変数のテーブルを使って、呼び出しを定義 `ds` の本体を使って書き直しただけのもので、
`s'` に見える変数がどれも値を持つことの検査。`hides` は、文に見えない変数の名前。元の文がその変数を読んでいれば、検査は通らない。 -/
def Scope.rewritten (s s' : Scope) (hides : List String) (ds : List (String × FunDef)) (os bs : List Original) : Bool :=
  ((typesOf s.types) Core.workName).isNone && ((s.hiding hides).types.all fun v => decide ((typesOf s.types) v.1 = some v.2)) &&
    Originals.readsB (typesOf (s.hiding hides).types ds) checkDepth os bs && Originals.keeps s.types s'.types os

/-- 意味: 解析器の答え `m` に、計算し直すと結果が変わりうるもの（`vol` の関数の呼び出しか、TABLESAMPLE）があること。 -/
def drawsIn (vol : Fn → Bool) (m : Msg) : Bool :=
  (callsOf m).any (fun c => (calledName c).any fun n => vol ⟨n.1, ⟨[], ⟨"", none, 0, none⟩, n.2, none⟩, false⟩) ||
    tally (fun _ => false) (fun x => x.type == "googlesql.ResolvedSampleScanProto") m != 0

/-- The join with an item that is computed again is written from the columns and the condition of the join. A variable in the condition, or a call of a function of the script, makes these
differ between the two readings, so that they cannot be compared. Then both readings take the join as it stands, and the premise `Translate.evaluationsPremise` says what that rests on.

意味: 文を読むとき、結合の項目を計算し直す形で読むか（`Env.varies`）。その形で読んだ文について、書き直しの検査（`Scope.rewritten`）が通らないなら、書かれたとおりの結合として
読む。 -/
def Script.Item.readAs (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : Env :=
  let compared : Bool := match it.steps env s m (it.rawBy env env s), it.originalBy env env s m with
    | .ok x, .ok os => match it.behind s x.1, it.behind s os.1 with
      | .ok bs, .ok ws => s.rewritten x.2 it.hides os.2 ws bs
      | _, _ => true
    | _, _ => true
  if env.varies.all fun vol => drawsIn vol m && compared then env else { env with varies := none }

/-- 意味: 文の答えを、`Script.Item.readAs` の決めた読み方で、書かれたことを失わずに読む。 -/
def Script.Item.raw (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : V (RawStmt × List (Col × String)) := it.rawBy env (it.readAs env s m) s m

/-- 意味: 変数を読む式と、スクリプトの関数の呼び出しを残したままの文（`Script.Item.originalBy`）を、`Script.Item.readAs` の決めた読み方で読んだもの。 -/
def Script.Item.original (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : V (List Original × List (String × FunDef)) := it.originalBy env (it.readAs env s m) s m

/-- 意味: 文 `it` が、Flowtract が条件のために書いたものなら、変数を残したまま読んだ文の並び `os` が、その役目のとおりの形の 1 文であること。 -/
def Script.Item.aimed (s : Scope) (it : Script.Item) (os : List Original) : Bool :=
  it.aim.all fun a => (a.named fun n => (s.var? n).map (·.table)).any fun a => match os with
    | [o] => (o.aimed a).isSome
    | _ => false

/-- 意味: すぐ前の文が FOR の問い合わせなら、変数を残したまま読んだ文の並び `os` が、その回の行の定数を変数に入れるだけの 1 文であること。 -/
def Script.Item.follows (s : Scope) (os : List Original) : Bool :=
  s.awaited.all fun r => match os with
    | [o] => o.round.any (·.same checkDepth r)
    | _ => false

/-- 意味: 関数 `f` の本体が、名前の付いた相手 1 つを、関数のすべての引数で、書かれた順に呼び出すだけのものであること。JavaScript の関数を、契約の相手の呼び出しとして読んだ形（`codeBody`）である。 -/
def ScopeFun.handsOver (f : ScopeFun) : Bool :=
  (callsOf f.body).any fun c => (calledName c).any fun call => decide (f.body = codeBody call (f.params.map (·.1)) (f.params.map (·.2)) f.type)

/-- A function in JavaScript has no body in the answer: its body is the call that `RawStmt.coded` wrote for the contract (`coded_accepted`), and nothing in it was replaced.

意味: 文の答え `m` が作った関数が、どれも、書かれた本体の中の呼び出しを、呼ばれる関数の本体に置き換えただけのものであることの検査。答えに本体が無い関数では、契約の相手を呼び出すだけの
ものであること（`ScopeFun.handsOver`）。`s` は文の前に、`s'` は後に見えるもの。 -/
def Scope.innerB (env : Env) (s s' : Scope) (m : Msg) : Bool :=
  s'.funs.all fun f => decide (f ∈ s.funs) || match functionBody? (s.withCalls env m).1 with
    | some b => f.innerB env env.withVariables checkDepth b (s.withCalls env m).2
    | none => f.handsOver

/-- **Every call that is replaced, against its function** (`Script.Placed`).

意味: 文の答え `m` の、置き換える関数の呼び出しのどれでも、置いた本体が、呼ばれる関数の本体の列の番号を付け替え、スクリプトが決めたタイムゾーンを書き入れただけのものであることの検査。文が
作る関数では、書かれた本体に、置き換えた本体より大きい番号の列が無いことも見る。`s` は文の前に、`s'` は後に見えるもの。 -/
def Scope.calledB (env : Env) (s s' : Scope) (m : Msg) : Bool :=
  sitesB env checkDepth (s.withCalls env m).2 &&
    s'.funs.all fun f => decide (f ∈ s.funs) || (functionBody? (s.withCalls env m).1).all fun b => decide (lastColumn b ≤ lastColumn f.body)

/-! ## What a statement that may not run can change -/

deriving instance DecidableEq for ScopeTemplate, Target, Saved

/-- 意味: 2 つの列の既定の値について分かっていることが同じであることの検査。 -/
def Default.sameB : (a b : Default) → Bool
  | .none, .none => true
  | .expr k e, .expr l f => decide (k = l) && Expr.same checkDepth e f
  | .unknown v, .unknown w => v == w
  | _, _ => false

theorem Default.sameB_eq (a b : Default) (h : a.sameB b = true) : a = b := by
  unfold Default.sameB at h
  split at h
  · rfl
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, Expr.same_eq _ _ _ h.2]
  · rw [beq_iff_eq.1 h]
  · cases h

/-- 意味: 2 つのテーブルについて分かっていることが、すべて同じであることの検査。 -/
def ScopeTable.sameB (a b : ScopeTable) : Bool :=
  sameAll Default.sameB a.defaults b.defaults && decide ((a.name, a.cols, a.limits, a.made, a.even) = (b.name, b.cols, b.limits, b.made, b.even)) &&
    decide ((a.filtered, a.expires, a.laid, a.steady) = (b.filtered, b.expires, b.laid, b.steady)) && decide (a.drawn = b.drawn)

theorem ScopeTable.sameB_eq (a b : ScopeTable) (h : a.sameB b = true) : a = b := by
  cases a; cases b
  simp only [ScopeTable.sameB, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at h
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10⟩, h11⟩ := h
  cases sameAll_eq Default.sameB_eq h1
  subst h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

/-- **What a statement that may not run leaves as it is.** In a run that takes another path the statement does nothing, so nothing that the reading of later statements rests on may
change with it: a later statement would be read as if it had run on every path. Only what is added to what has to be confirmed, the variables, and the notes on passed-over statements can differ.

意味: 文の前に見えるもの `s` と、後に見えるもの `s'` で、テーブル（列、制限、既定の値、分割）、消したテーブル、関数、手続き、既定のタイムゾーンなど、後の文の読み方を決めるものが同じであること。
違ってよいのは、変数、外で確かめること（`notes`、`assumed`、`kinds`、`answered`、`unsettled`）、読むか書くテーブルの記録（`visits`、`commands`）、どの道でも作った関数と手続き（`sure`。条件の付いた文は、加えない）、使うもの（`met`）、FOR の次の行（`awaited`）だけである。 -/
structure Scope.Holds (s s' : Scope) : Prop where
  target : s'.target = s.target
  tables : s'.tables = s.tables
  dropped : s'.dropped = s.dropped
  ended : s'.ended = s.ended
  funs : s'.funs = s.funs
  templates : s'.templates = s.templates
  functions : s'.functions = s.functions
  procedures : s'.procedures = s.procedures
  job : s'.job = s.job
  copied : s'.copied = s.copied
  fading : s'.fading = s.fading
  replaced : s'.replaced = s.replaced
  zone : s'.zone = s.zone
  folded : s'.folded = s.folded
  within : s'.within = s.within
  undoing : s'.undoing = s.undoing
  keys : s'.keys = s.keys
  objects : s'.objects = s.objects
  altered : s'.altered = s.altered

/-- 意味: `Scope.Holds` の検査。 -/
def Scope.holdsB (s s' : Scope) : Bool :=
  sameAll ScopeTable.sameB s'.tables s.tables && decide (s'.target = s.target) && decide (s'.dropped = s.dropped) && decide (s'.ended = s.ended) && decide (s'.funs = s.funs) &&
    decide (s'.templates = s.templates) && decide (s'.functions = s.functions) && decide (s'.procedures = s.procedures) && decide (s'.job = s.job) && decide (s'.copied = s.copied) &&
    decide (s'.fading = s.fading) && decide (s'.replaced = s.replaced) && decide (s'.zone = s.zone) && decide (s'.folded = s.folded) && decide (s'.within = s.within) &&
    decide (s'.undoing = s.undoing) && decide (s'.keys = s.keys) && decide (s'.objects = s.objects) && decide (s'.altered = s.altered)

theorem Scope.holdsB_ok {s s' : Scope} (h : s.holdsB s' = true) : s.Holds s' := by
  simp only [Scope.holdsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩ := h
  exact ⟨h2, sameAll_eq ScopeTable.sameB_eq h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-! ## Every key is asked where it can be broken -/

/-- 意味: 文に付いた条件の変数。 -/
def Command.flag? : Command → Option String
  | .gated f _ => some f
  | _ => none

/-- 意味: 文から条件を除いたもの。 -/
def Command.unguarded : Command → Command
  | .gated _ c => c
  | c => c

/-- 意味: 2 つの文が、同じ ASSERT であること。 -/
def Command.sameAsk : Command → Command → Bool
  | .assert q, .assert r => decide (q.output = r.output) && q.asRead == r.asRead && Scan.same 64 q.scan r.scan
  | _, _ => false

theorem Command.sameAsk_eq {a b : Command} (h : a.sameAsk b = true) : a = b := by
  unfold Command.sameAsk at h
  split at h
  · rename_i q r
    obtain ⟨o, s, f⟩ := q; obtain ⟨o', s', f'⟩ := r
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [h.1.1, h.1.2, Scan.same_eq _ _ _ h.2]
  · cases h

/-- 意味: 文の並び `cs` のどこかに確認 `ask` があり、その後の文がどれも、テーブル `t` のキー `k` を破りえないこと。 -/
def endsAsked (ask : Command) (t : ScopeTable) (k : TableKey) : List Command → Bool
  | [] => false
  | c :: cs => endsAsked ask t k cs || (c.sameAsk ask && cs.all (·.sparesKey t k))

/-- **What was made of a statement leaves no known key open.** It looks at the commands themselves, whichever part of the reading wrote them: a statement, new rows of a contract, a ROLLBACK, a statement under a condition.

意味: 文の後に見えるテーブルの、在るかもしれないどのキーも、`cs` の中で確かめてあるか、文の前から同じ形で在って、`cs` が破りえないこと。条件の付いた文があれば、どれも同じ変数 `f` の条件で、
`cs` は `f` を変えず、条件が成り立つときも成り立たないときも、そうであること。最初の文の前から在るかもしれないキー（`Scope.known`）と、文のどの間にも現れうるキー（`Scope.anytime`）は、文によって変わらない。契約の述べる処理の途中にあるキーは、除く。確認を作れないキーを、`cs` が破りうるなら、成り立たない。 -/
def Scope.keysFollow (s s' : Scope) (cs : List Command) : Bool :=
  decide (s'.known = s.known ∧ s'.anytime = s.anytime) && s'.tables.all fun t => (s'.mayHave t).eraseDups.all fun k => s'.pending t k || match s'.keyCheck t k with
    | none => s.carriesKey s' t k && cs.all (·.sparesKey t k)
    | some ask => k.refers.all (fun r => (Analyzer.nameParts? r.1).isSome) &&
      ((s.carriesKey s' t k && (cs.map (·.unguarded)).all (·.sparesKey t k)) || endsAsked ask t k (cs.map (·.unguarded))) &&
      match cs.findSome? (·.flag?) with
      | none => true
      | some f => ofVariable f && cs.all (fun c => c.flag?.all (· == f) && !(c.writes ++ c.dropped).contains f) && s.carriesKey s' t k && cs.all (·.staysKey s' t k)

/-- 意味: 答え `m` の `LIMIT` か `OFFSET` に、整数の定数でない式が書かれていること。 -/
def countsComputed (m : Msg) : Bool :=
  tally (fun _ => false) (fun x => x.type == "googlesql.ResolvedLimitOffsetScanProto" &&
    ["limit", "offset"].any fun f => (oneMsg x f).any fun e => (oneMsg e "resolved_literal_node").isNone) m != 0

/-- 意味: 文の書き直しを確かめられないときの、理由と、代わりの書き方。`LIMIT` か `OFFSET` の後の変数は、BigQuery も受け付けない。 -/
def unconfirmed (m : Msg) : String × String :=
  if countsComputed m then
    ("a variable or an expression behind LIMIT or OFFSET; written there directly, BigQuery refuses it (\"LIMIT expects an integer literal or parameter\")",
      "an integer literal there; or EXECUTE IMMEDIATE with a parameter there whose value the script itself determines")
  else ("a statement in which Flowtract cannot confirm that it replaced the variables and the calls of functions correctly", "values computed into variables of their own before the statement")

/-- 意味: 関数の呼び出しに置いた本体を確かめられないときの、理由と、代わりの書き方。`zone` は、文の呼び出しに書き入れるタイムゾーンである。スクリプトが決めていないときと、関数を作る文では、書き入れるものは無く、番号の付け替えだけが確かめられていない。 -/
def bodyUnclear (zone : Option ZoneSet) : String × String :=
  match zone with
  | none => ("a body in which Flowtract cannot confirm that it changed nothing but the numbers of the columns", "the expression of the body written in the place of the call")
  | some _ => ("a body in which Flowtract cannot confirm that it wrote the time zone of SET @@time_zone into it correctly", "the time zone written in the body")

/-- 意味: スクリプトの文 1 つがすることと、次の文の前に見えるもの。一部の道でだけ実行する文には、条件が付く（`Script.Item.behind`）。そのような文が、後の文の読み方を決めるもの（`Scope.Holds`）を変えるなら断る。変数を読む所を変数のテーブルを使って書き直した文を、書き直す前の文と比べ
（`Scope.rewritten`）、書き直しが正しいと確かめられなければ断る。実行環境について確認することは、まだ加えていない。 -/
def Script.Item.effect (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : V (List Command × Scope) := do
  let x ← it.steps env s m (it.raw env s)
  let os ← it.original env s m
  let bs ← it.behind s x.1
  let ws ← it.behind s os.1
  if s.rewritten x.2 it.hides os.2 ws bs = false then
    notCovered "a script" (unconfirmed m).1 (unconfirmed m).2
  let cs := bs.map Original.command
  -- no part of this statement is taken for a part of the next one
  if Script.closed cs = false then refuse (.inconsistent "script" "a query that stands beside no statement")
  if it.aimed s os.1 = false then refuse (.inconsistent "script" "a statement written for a condition")
  if s.innerB env x.2 (unplaced (s.placed it.sql m)) = false then
    notCovered "CREATE FUNCTION" "a body in which Flowtract cannot confirm that it replaced the calls of other functions correctly" "a body without these calls, or with every argument that can fail used once"
  if s.calledB env x.2 (unplaced (s.placed it.sql m)) = false then
    notCovered "a call of a function of the script" (bodyUnclear (if makesFunction (unplaced (s.placed it.sql m)) then none else s.zone)).1
      (bodyUnclear (if makesFunction (unplaced (s.placed it.sql m)) then none else s.zone)).2
  if Script.Item.follows s os.1 = false then
    refuse (.value "script" "FOR" "a round whose value Flowtract cannot confirm to be the row of its query" "constants written plainly in UNNEST([…]); or the statements of the loop written out")
  if (it.gate.all fun _ => s.holdsB x.2) = false then
    refuse (.value "script" "IF or CASE" "a statement that is run on some paths only and changes, for the statements behind it, a column, a default value, NOT NULL, a length or an expiration of a table, a function, or which models, views, external tables and datasets there are" statementsBehind)
  let unseen := x.2.unseenRefs fun t k => s.carriesKey x.2 t k && cs.all (·.sparesKey t k)
  if unseen.isEmpty = false then
    notCovered "FOREIGN KEY" (unseenRefText (unseen.headD ("", ""))).1 (unseenRefText (unseen.headD ("", ""))).2
  if s.keysFollow x.2 cs = false then refuse (.inconsistent "script" "a declared key that is not asked after a statement that can break it")
  .ok (cs, x.2)

/-- 意味: トランザクションの中なら、答え `m` の文までに使われた、現在の時刻の種類。関数の本体の中も見る。 -/
def Scope.momentsAfter (s : Scope) (m : Msg) : Option (List NowKind) := s.within.map fun l => (l ++ nowKinds (inlined s.funs m)).eraseDups

/-- The documentation of BigQuery says that a persistent function cannot refer to a temporary one, which ends with the job.

意味: 残る関数を作る文 `m` を、本体が一時的な関数を呼ぶために断る理由。呼ばれる関数ごとに 1 つ。
例: 同じスクリプトの `CREATE TEMP FUNCTION f` の後の、本体が `f(x)` の `CREATE OR REPLACE FUNCTION p.d.g`。 -/
def Scope.shortLived (s : Scope) (m : Msg) : List ReadRefusal :=
  if makesFunction m && tally (fun _ => false) (fun x => x.get? "create_scope" == some [.enum "CREATE_TEMP"]) m == 0 then
    let called := (callsOf m).filterMap fun c => (calledName c).map (·.1)
    (s.funs.filter fun f => (lastingParts? f.name).isNone && f.answered.any called.contains).map fun f =>
      .value "script" "CREATE FUNCTION" ("a call of the temporary function " ++ f.name ++ " in the body of a function that stays, which BigQuery does not allow")
        "a body that calls functions that stay"
  else []

/-! ## Which statements satisfy a demand for a partition filter

Asked of the statement as it was read, where every table still has its own name: later each version of a table gets a name of its own. -/

/-- 意味: 行を変える文 `d` の中の式とソースの行が、名前 `n` のテーブルを読むところが、どれも、列 `key` を絞る条件の下にあること。 -/
def Dml.pruned (n : String) (key : Option String) : Dml → Bool
  | .truncate => true
  | .insert ss => ss.all fun s => s.1.pruned n key [] && Expr.allPruned n key s.2
  | .update e sets => Expr.allPruned n key (e :: sets.filterMap id)
  | .delete e => e.pruned n key
  | .merge s e cs => s.pruned n key [] && Expr.allPruned n key (e :: cs.flatMap fun c => c.cond :: c.act.getD [])

/-- **Which changes of a table BigQuery accepts where the table demands a filter.** A closed list (observed 2026-12-26, a finite number of statements). A filter in ON does not
cover `WHEN NOT MATCHED BY SOURCE`, which needs one of its own. Beside `WHEN NOT MATCHED [BY TARGET]` it was enough where the rows and the join
key of the source come from tables, and not where constants supply them. A comparison with a column of the source is no filter.
On 2026-12-28 the condition that dbt adds was refused in every MERGE whose source was a row of constants; each of them had an INSERT clause. Which source stood in the statements of 2026-12-26 without an INSERT is not recorded. With a row of constants
and no INSERT clause a filter in ON, in WHEN MATCHED and in WHEN NOT MATCHED BY SOURCE was accepted (2026-12-28, once each). So a filter in ON beside an INSERT counts only where the rows of the source come from tables, and ON FALSE only where the source reads some table.
On the same day a MERGE that has both an INSERT clause and WHEN NOT MATCHED BY SOURCE was refused wherever its filters stood, unless ON was FALSE; and in the condition of WHEN NOT MATCHED BY SOURCE the
conditions with IS NULL and IS NOT NULL were refused (`Expr.nullTests`), again unless ON was FALSE.

A condition that is FALSE needs no filter, also `WHEN MATCHED AND FALSE` and `WHEN NOT MATCHED BY SOURCE AND FALSE` beside an ON without one (2026-12-28, once each).

意味: 行を変える文 `d` が、変えるテーブル `t` の列 `key` を、要求を満たすと分かる形で絞っていること。INSERT と TRUNCATE には、条件が要らない。どの条件も、FALSE（`Expr.isNever`）なら、絞らなくてよい。UPDATE と DELETE では、条件が絞る。
MERGE では、次の 1 か 2 のどちらかのとき。

1. INSERT の句が無く、かつ、どの句も自分の条件が絞る（変数を読む UPDATE と DELETE を書き直した形は、これに当たる）。
2. 次の (a) と (b) が、両方とも成り立つ。
   (a) `ON` が FALSE なら、ソースがテーブルを読む。FALSE でなければ、`ON` が絞っている。
   (b) `WHEN NOT MATCHED BY SOURCE` のどの句も、自分の条件が絞り、かつ、`WHEN NOT MATCHED [BY TARGET]` の句があるなら、`ON` が FALSE であるか、次の 3 つがすべて成り立つ。
       `WHEN NOT MATCHED BY SOURCE` の句が無い。`ON` が読むソースの列（変数の値を足した列を除く）が、どれもテーブルの列から計算したものである（`Scan.tableColumns`）。`ON` の `AND` でつないだ条件に、その列の 1 つと `t` の列が等しいというものがある（`Expr.joined`）。

`WHEN NOT MATCHED BY SOURCE` の句の条件は、`ON` が FALSE でなければ、列そのものについての `IS NULL`、`IS NOT NULL`、`NOT IN` を部分に持つと（`Expr.nullTests`）、絞っているとは数えない。
`vs` は、パイプラインのビューと、その列のうち、テーブルの列から計算したもの。 -/
def Dml.filters (vs : List (String × Option (List String))) (t : Target) (key : Option String) (d : Dml) : Bool :=
  let on_ (free : Bool) (e : Expr) := t.cols.any fun c => e.prunes.contains c.id && (free || !e.nullTests.contains c.id) && some c.name.toLower == key.map (·.toLower)
  let by_ := on_ true
  match d with
  | .insert _ | .truncate => true
  | .update e _ | .delete e => e.isNever || by_ e
  | .merge s on cs =>
    let never := on.isNever
    let keys := ((on.around.map (·.1)).filter fun c => !Core.isVariable c.table && !t.cols.any (·.id == c.id)).map (·.id)
    let meets (a b : ColId) := t.cols.any (·.id == a) && keys.contains b
    let tables := s.mentions.any fun n => !Core.isVariable n && vs.lookup (current n) != some none
    let own (c : Clause) := c.cond.isNever || on_ (never || c.side matches .both) c.cond
    (cs.all fun c => !(c.side matches .source) && own c) || (if never then tables else by_ on) && cs.all fun c => match c.side with
      | .both => true
      | .source => never || !(cs.any fun c => c.side matches .target) && (s.tableColumns vs []).any fun is => keys.all is.contains && on.joined.any fun p => meets p.1 p.2 || meets p.2 p.1
      | .target => own c

/-- 意味: 行を変える文が、式とソースの行の中で、名前で挙げるテーブル。変えるテーブルは、式が読むときだけ入る。 -/
def Dml.mentions : Dml → List String
  | .truncate => []
  | .insert ss => ss.flatMap fun s => s.1.mentions ++ Expr.allMentions s.2
  | .update e sets => Expr.allMentions (e :: sets.filterMap id)
  | .delete e => e.mentions
  | .merge s e cs => s.mentions ++ Expr.allMentions (e :: cs.flatMap fun c => c.cond :: c.act.getD [])

/-- 意味: 文が読むか、その行を変えるテーブルの、文に書かれた名前。過去の版の名前と、変数のテーブルも入る。 -/
def Command.mentions : Command → List String
  | .dml t d => t.name :: d.mentions
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => q.scan.mentions
  | .gated _ c => c.mentions
  | .empty .. | .drop .. => []

/-- 意味: 文 `c` が、テーブル `n` の行を読まないこと。`n` への INSERT と TRUNCATE は、書くだけである。UPDATE、DELETE、MERGE は、`n` の行を読む。過去の版を読むことも、読むことに数える。Flowtract が置いた、キーの確認（`noneBreaks`）は数えない。 -/
def Command.leavesUnread (n : String) : Command → Bool
  | .dml t d => (t.name != n || match d with
      | .insert _ | .truncate => true
      | _ => false) && d.mentions.all (current · != n)
  | .assert q => q.output.map (·.1) == [keyColumn] || q.scan.mentions.all (current · != n)
  | .create _ _ _ q | .set _ q | .query _ q => q.scan.mentions.all (current · != n)
  | .gated _ c => c.leavesUnread n
  | .empty .. | .drop .. => true

/-- 意味: 文が、名前 `n` のテーブルを読むか変えるどのところでも、`n` が列 `key` で分割されているときの絞り込みの要求を、満たすと分かること。`key` が無ければ、条件が要らないと分かること。
`COPY` と `CLONE` の元の読み取りには、条件が要らない。`vs` は、`Dml.filters` のもの。 -/
def Command.sure (vs : List (String × Option (List String))) (n : String) (key : Option String) : Command → Bool
  | .dml t d => d.pruned n key && (t.name != n || d.filters vs t key)
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => q.scan.isCopy || q.scan.pruned n key []
  | .gated _ c => c.sure vs n key
  | .empty .. | .drop .. => true

/-- 意味: 文から、それを一部の道でだけ実行する条件を除いたもの。 -/
def Command.ungated : Command → Command
  | .gated _ c => c.ungated
  | c => c

theorem Command.sure_ungated (vs : List (String × Option (List String))) (n : String) (key : Option String) : ∀ c : Command, c.ungated.sure vs n key = c.sure vs n key
  | .gated _ c => by rw [ungated, sure]; exact c.sure_ungated vs n key
  | .dml .. | .create .. | .set .. | .assert .. | .query .. | .empty .. | .drop .. => rfl

/-- 意味: 絞り込みを要求するテーブルを読むか変える文の、直し方。 -/
def filterAdvice : String :=
  "a comparison of the partitioning column with a constant: in WHERE of a query, an UPDATE or a DELETE; in a MERGE in ON, or in every WHEN MATCHED if it inserts nothing, and in every WHEN NOT MATCHED BY SOURCE (not only IS NULL or IS NOT NULL). " ++
    "A condition that is true for every row, one made of variables of the script and one on another column are no filter. A read inside a subquery, an EXISTS or an entry of WITH needs a filter of its own. " ++
    "A MERGE with WHEN NOT MATCHED BY SOURCE that also inserts was refused with any filter unless ON is FALSE: write ON FALSE, and the comparison in every WHEN NOT MATCHED BY SOURCE"

/-- 意味: 変えるテーブルの、名前が `key` の列（大文字と小文字は区別しない）。 -/
def Target.keyed (t : Target) (key : Option String) : List ColId := (t.cols.filter fun c => some c.name.toLower == key.map (·.toLower)).map (·.id)

/-- 意味: 絞り込みを要求するテーブル `t` の分割の列の識別番号。分割の列が分からなければ（`key` が「なし」か、`t` に無い）、どの列もそうかもしれないとする。 -/
def Target.splits (t : Target) (key : Option String) : List ColId := if (t.keyed key).isEmpty then t.cols.map (·.id) else t.keyed key

/-- 意味: `t` の行を選ぶ条件 `e` が、FALSE（`Expr.isNever`）でもなく、分割の列を、絞り込みと認める形で絞ってもいない（`Expr.filtering`）こと。 -/
def Target.lacks (t : Target) (key : Option String) (e : Expr) : Bool := !e.isNever && !e.filtering (t.splits key)

/-- Refused is what Flowtract does not recognise as filtered, and not only what BigQuery was seen to refuse: a condition that is true for every row, one made of variables and one on another column were
refused at every trial, and a filter in another form was not tried or was refused (2026-12-26 to 2026-12-28). What is let through without being recognised by `Dml.filters` has a filter that is recognised, at a place
of which it is not known whether it is enough; its premise names the statement (`Translate.unsettledText`).
A filter in the condition of `WHEN MATCHED` was seen to be enough where the MERGE inserts nothing, and not beside `WHEN NOT MATCHED THEN INSERT` (2026-12-27, once each).
A MERGE with both `WHEN NOT MATCHED [BY TARGET]` and `WHEN NOT MATCHED BY SOURCE` was refused wherever its filters stood, and accepted with `ON FALSE` and a filter on the partitioning column in the condition of
`WHEN NOT MATCHED BY SOURCE` or the condition FALSE there, with and without `WHEN MATCHED` (2026-12-28, once each). A MERGE that inserts from a row of constants was refused with every filter in ON (2026-12-28).

意味: 行を変える文 `d` が、列 `key` での絞り込みを要求するテーブル `t` の行を選ぶ条件に、要る絞り込みが無いとみなすこと。条件に絞り込みが無いとは、`Target.lacks` のことである。
* UPDATE と DELETE — 条件に絞り込みが無い
* `WHEN NOT MATCHED [BY TARGET]` のある MERGE — `ON FALSE` でなく、`ON` に絞り込みが無いか、ソースがどのテーブルも読まないか、`WHEN NOT MATCHED BY SOURCE` の句もある
* `WHEN MATCHED` のある MERGE — `ON` にも、`WHEN MATCHED` のどれかの句の条件にも絞り込みが無く、`WHEN NOT MATCHED BY SOURCE` の句も無い
* `WHEN NOT MATCHED BY SOURCE` のある MERGE — そのどれかの句の条件に、絞り込みが無いか、`ON FALSE` でないのに、列が NULL かどうかだけを調べる（`Expr.nullOnly`） -/
def Dml.unfiltered (t : Target) (key : Option String) (d : Dml) : Bool :=
  match d with
  | .update e _ | .delete e => t.lacks key e
  | .merge s on cs =>
    let has (side : Side) := cs.any (·.side = side)
    (!on.isNever && has .source && (t.lacks key on || s.mentions.all Core.isVariable || has .target)) || (t.lacks key on && !has .target && cs.any fun c => c.side = .both && t.lacks key c.cond) ||
      cs.any fun c => c.side = .target && (t.lacks key c.cond || !on.isNever && c.cond.nullOnly (t.splits key))
  | .insert _ | .truncate => false

/-- 意味: 行を変える文が、式とソースの行の中で、名前 `n` のテーブルを、名前（小文字）が `keys` の列で絞らずに読むところ（`Scan.openReads`）。 -/
def Dml.openReads (n : String) (keys : Option (List String)) : Dml → List OpenRead
  | .truncate => []
  | .insert ss => ss.flatMap fun s => s.1.openReads n keys [] ++ Expr.allOpen n keys [] s.2
  | .update e sets => Expr.allOpen n keys [] (e :: sets.filterMap id)
  | .delete e => e.openReads n keys []
  | .merge s e cs => s.openReads n keys [] ++ Expr.allOpen n keys [] (e :: cs.flatMap fun c => c.cond :: c.act.getD [])

/-- 意味: 文が、名前 `n` のテーブルかビューを、名前（小文字）が `keys` の列で絞らずに読むところ（`Scan.openReads`）。`COPY` と `CLONE` の元の読み取りは、除く。 -/
def Command.openReads (n : String) (keys : Option (List String)) : Command → List OpenRead
  | .dml _ d => d.openReads n keys
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => if q.scan.isCopy then [] else q.scan.openReads n keys []
  | .gated _ c => c.openReads n keys
  | .empty .. | .drop .. => []

/-- **Statements BigQuery refuses because of the demand for a partition filter, as far as this is known.** Between this and `Command.sure` lies what is not known. COPY and CLONE of a table that demands a filter were accepted (2026-12-26).

意味: 文が、列 `key` での絞り込みを要求する、名前 `n` のテーブルを、絞り込みなしで読むか（`Scan.openReads`）、BigQuery が絞り込みが無いとして断るとみなす形で変える（`Dml.unfiltered`）こと。一部の道でだけ実行する文も、実行すれば断られるので、同じに見る。
`COPY` と `CLONE` の元の読み取りは、除く。 -/
def Command.unfiltered (n : String) (key : Option String) (c : Command) : Bool :=
  (match c.ungated with
    | .dml t d => t.name == n && d.unfiltered t key
    | _ => false) || !(c.openReads n (key.map ([·.toLower]))).isEmpty

/-- 意味: 文が、宣言されたキーを確かめるために Flowtract が加えた ASSERT（`noneBreaks`）であること。著者の文では、出力の列の名前が違う（`RawStmt.commands`）。 -/
def Command.checksKey (c : Command) : Bool := match c.ungated with
  | .assert q => q.checksKey
  | _ => false

/-- 意味: 文の種類と、文が書くテーブル。文を一部の道でだけ実行することも示す。変数を読む UPDATE と DELETE と、ソースのある UPDATE は、MERGE として読むので、どちらとも言う。ループの条件なども、ASSERT として読む。文を名指す文章に使う。例: `MERGE INTO p.mart.stock` -/
def Command.kindText : Command → String
  | .dml t (.insert _) => "INSERT INTO " ++ t.name
  | .dml t (.update ..) => "UPDATE " ++ t.name
  | .dml t (.delete _) => "DELETE FROM " ++ t.name
  | .dml t (.merge _ _ [⟨.both, _, act⟩]) => (if act.isSome then "an UPDATE or a MERGE that updates " else "a DELETE or a MERGE that deletes from ") ++ t.name
  | .dml t (.merge ..) => "MERGE INTO " ++ t.name
  | .dml t .truncate => "TRUNCATE TABLE " ++ t.name
  | .create n .. | .empty n .. => "CREATE TABLE " ++ n
  | .drop n _ => "DROP TABLE " ++ n
  | .set .. => "SET or DECLARE, or the condition of IF or CASE"
  | .assert _ => "ASSERT, or the condition or the text that IF, CASE, a loop or EXECUTE IMMEDIATE computes"
  | .query .. => "a query"
  | .gated _ c => c.kindText ++ " under a condition"

theorem Target.keyed_mem {t : Target} {key : Option String} {k : ColId} (h : k ∈ t.keyed key) : ∃ v ∈ t.cols, v.id = k ∧ some v.name.toLower = key.map (·.toLower) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
  exact ⟨v, (List.mem_filter.1 hv).1, rfl, eq_of_beq (List.mem_filter.1 hv).2⟩

/-- 意味: `t` の行を選ぶ条件 `e` が、FALSE（`Expr.isNever`）か、`t` の分割の列を、絞り込みと認める形で絞っていること。分割の列が分からなければ、どの列を絞っていてもよい。 -/
def Target.Filtered (t : Target) (key : Option String) (e : Expr) : Prop :=
  e.isNever = true ∨ ∃ v ∈ t.cols, v.id ∈ e.prunes ∧ (some v.name.toLower = key.map (·.toLower) ∨ t.keyed key = [])

theorem Target.filtered_of {t : Target} {key : Option String} {e : Expr} (h : t.lacks key e = false) : t.Filtered key e := by
  unfold lacks at h
  cases hn : e.isNever with
  | true => exact .inl hn
  | false =>
    rw [hn] at h
    simp only [Bool.not_false, Bool.true_and, Bool.not_eq_false', Expr.filtering, List.any_eq_true, List.contains_iff_mem] at h
    obtain ⟨k, hk, hm⟩ := h
    unfold splits at hm
    split at hm
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
      exact .inr ⟨v, hv, hk, .inr (List.isEmpty_iff.1 ‹_›)⟩
    · obtain ⟨v, hv, rfl, e⟩ := Target.keyed_mem hm
      exact .inr ⟨v, hv, hk, .inl e⟩

/-- 題名: 絞り込みを要求するテーブルを変える、断らない MERGE では、`WHEN NOT MATCHED BY SOURCE` のどの句の条件も、FALSE か、分割の列を絞っている。INSERT の句があれば、`ON FALSE` か、`ON` が絞り、ソースがテーブルを読み、`WHEN NOT MATCHED BY SOURCE` の句が無い。
`WHEN MATCHED` があれば、`ON` が FALSE か絞っているか、INSERT の句が無くて、`WHEN MATCHED` のどの句の条件も FALSE か絞っているか、`WHEN NOT MATCHED BY SOURCE` の句もある

述べていないこと: BigQuery が、断らない形を受け付けること。

変数:
* `t` — 変えるテーブル。例: 日付の列 `d` で分割した `p.raw.stock`
* `key` — 分割の列の名前。例: `d`
* `s` — ソース
* `on` — `ON` の条件
* `cs` — 句の並び -/
theorem Dml.unfiltered_clauses {t : Target} {key : Option String} {s : Scan} {on : Expr} {cs : List Clause} (h : Dml.unfiltered t key (.merge s on cs) = false) :
    (∀ c ∈ cs, c.side = .target → t.Filtered key c.cond ∧ (on.isNever = true ∨ c.cond.nullOnly (t.splits key) = false)) ∧
    ((∃ c ∈ cs, c.side = .source) → on.isNever = true ∨ t.Filtered key on ∧ (∃ n ∈ s.mentions, Core.isVariable n = false) ∧ ∀ c ∈ cs, c.side ≠ .target) ∧
    ((∃ c ∈ cs, c.side = .both) → t.Filtered key on ∨ (∀ c ∈ cs, c.side ≠ .source) ∧ ((∃ c ∈ cs, c.side = .target) ∨ ∀ c ∈ cs, c.side = .both → t.Filtered key c.cond)) := by
  unfold Dml.unfiltered at h
  dsimp only at h
  obtain ⟨h, h3⟩ := Bool.or_eq_false_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
  have has {x : Side} (hx : ∃ c ∈ cs, c.side = x) : cs.any (·.side = x) = true := by
    obtain ⟨c, hc, he⟩ := hx; exact List.any_eq_true.2 ⟨c, hc, by simp [he]⟩
  have hasnt {x : Side} (hx : cs.any (·.side = x) = false) : ∀ c ∈ cs, c.side ≠ x := fun c hc he => by
    rw [has ⟨c, hc, he⟩] at hx; cases hx
  have source (hs : ∃ c ∈ cs, c.side = .source) : on.isNever = true ∨ t.Filtered key on ∧ (∃ n ∈ s.mentions, Core.isVariable n = false) ∧ ∀ c ∈ cs, c.side ≠ .target := by
    rw [has hs] at h1
    cases hn : on.isNever with
    | true => exact .inl rfl
    | false =>
      rw [hn] at h1
      simp only [Bool.not_false, Bool.true_and] at h1
      obtain ⟨h1, h5⟩ := Bool.or_eq_false_iff.1 h1
      obtain ⟨h1, h4⟩ := Bool.or_eq_false_iff.1 h1
      exact .inr ⟨t.filtered_of h1, by simpa using List.all_eq_false.1 h4, hasnt h5⟩
  refine ⟨fun c hc he => ?_, source, fun hb => ?_⟩
  · have := List.any_eq_false.1 h3 c hc
    simp only [he, decide_true, Bool.true_and, Bool.not_eq_true] at this
    obtain ⟨h5, h6⟩ := Bool.or_eq_false_iff.1 this
    refine ⟨t.filtered_of h5, ?_⟩
    cases hn : on.isNever with
    | true => exact .inl rfl
    | false => rw [hn] at h6; exact .inr (by simpa using h6)
  · cases ho : t.lacks key on with
    | false => exact .inl (t.filtered_of ho)
    | true =>
      refine .inr ⟨?_, ?_⟩
      · cases hs : cs.any (·.side = .source) with
        | false => exact hasnt hs
        | true =>
          rw [ho, hs] at h1
          have hn : on.isNever = true := by simpa using h1
          rw [Target.lacks, hn] at ho; cases ho
      · cases ht : cs.any (·.side = .target) with
        | true => obtain ⟨c, hc, he⟩ := List.any_eq_true.1 ht; exact .inl ⟨c, hc, by simpa using he⟩
        | false =>
          rw [ho, ht] at h2
          simp only [Bool.not_false, Bool.true_and] at h2
          exact .inr fun c hc he => t.filtered_of (by simpa [he] using List.any_eq_false.1 h2 c hc)

/-- 意味: テーブル `t` を作る文に書かれた、分割の列の名前。書かれていないか、スクリプトの外のテーブルから引き継いだなら「なし」。 -/
def ScopeTable.splitColumn (t : ScopeTable) : Option String :=
  (t.laid.1.1.flatMap (namesIn ·.msg)).find? fun n => t.cols.any fun c => sameName c.1 n

/-- The demand is known here from a CREATE TABLE of the script with the option. The demand of a setting is judged by the same rule after all nodes are read (`Translate.openFault?`).

意味: 文のすること `cs` のどれかが、絞り込みを要求すると分かっているテーブルを、BigQuery が断るとみなす形で読むか変えるとき（`Command.unfiltered`）、断る理由。`cs` は、BigQuery に送られるもの（`Script.Item.sent`）。`s` は、文の前に見えるもの。 -/
def Scope.demandFault? (s : Scope) (cs : List Command) : Option ReadRefusal :=
  (s.tables.find? fun t => t.filtered == some true && cs.any fun c => c.unfiltered t.name t.splitColumn).map fun t =>
    .value "script" "a partition filter" ((match cs.find? fun c => c.unfiltered t.name t.splitColumn with | some c => c.kindText | none => "a statement") ++ ", which reads or changes " ++ t.name ++ ", a table that demands a partition filter (require_partition_filter), without a filter on the partitioning column that Flowtract recognises there: BigQuery refused statements of this form, or the form was not tried") filterAdvice

/-- **Clause by clause: which MERGE counts as filtered.**

題名: 絞り込みの要求を満たすと認める MERGE では、`WHEN NOT MATCHED BY SOURCE` のどの句の条件も、FALSE か、分割の列を絞っている。INSERT の句もあれば、`ON FALSE` である。`ON FALSE` でなければ、`ON` も分割の列を絞っているか、INSERT の句が無くて、どの句の条件も FALSE か絞っている

述べていないこと: BigQuery が、認めた形を受け付けること。有限回の観測による（`filterForms`）。

変数:
* `vs` — ビューと、その列のうち、テーブルの列から計算したもの
* `t` — 変えるテーブル。例: 日付の列 `d` で分割した `p.raw.stock`
* `key` — 分割の列の名前。例: `d`
* `s` — ソース
* `on` — `ON` の条件
* `cs` — 句の並び -/
theorem Dml.filters_clauses {vs : List (String × Option (List String))} {t : Target} {key : Option String} {s : Scan} {on : Expr} {cs : List Clause}
    (h : Dml.filters vs t key (.merge s on cs) = true) :
    (∀ c ∈ cs, c.side = .target → c.cond.isNever = true ∨ ∃ k ∈ t.cols, k.id ∈ c.cond.prunes ∧ some k.name.toLower = key.map (·.toLower)) ∧
    ((∃ c ∈ cs, c.side = .source) → (∃ c ∈ cs, c.side = .target) → on.isNever = true) ∧
    (on.isNever = false → (∃ k ∈ t.cols, k.id ∈ on.prunes ∧ some k.name.toLower = key.map (·.toLower)) ∨
      ∀ c ∈ cs, c.side ≠ .source ∧ (c.cond.isNever = true ∨ ∃ k ∈ t.cols, k.id ∈ c.cond.prunes ∧ some k.name.toLower = key.map (·.toLower))) := by
  have own : ∀ {b : Bool} {e : Expr}, (e.isNever || t.cols.any fun c => e.prunes.contains c.id && (b || !e.nullTests.contains c.id) && some c.name.toLower == key.map (·.toLower)) = true →
      e.isNever = true ∨ ∃ k ∈ t.cols, k.id ∈ e.prunes ∧ some k.name.toLower = key.map (·.toLower) := fun h => (Bool.or_eq_true_iff.1 h).imp id fun h => by
    simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨k, hk, ⟨h3, -⟩, h4⟩ := h
    exact ⟨k, hk, h3, h4⟩
  simp only [filters] at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have each : ∀ c ∈ cs, c.side ≠ .source ∧ (c.cond.isNever = true ∨ ∃ k ∈ t.cols, k.id ∈ c.cond.prunes ∧ some k.name.toLower = key.map (·.toLower)) := fun c hc => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h c hc)
      exact ⟨(fun e => by rw [e] at h1; cases h1), own h2⟩
    exact ⟨fun c hc _ => (each c hc).2, fun ⟨a, ha, hs⟩ _ => absurd hs (each a ha).1, fun _ => .inr each⟩
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have h2 := List.all_eq_true.1 h2
    refine ⟨fun c hc ht => ?_, fun ⟨a, ha, hs⟩ ⟨b, hb, ht⟩ => ?_, fun hn => ?_⟩
    · have := h2 c hc
      simp only [ht] at this
      exact own this
    · have := h2 a ha
      simp only [hs, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
      rcases this with h | ⟨h, -⟩
      · exact h
      · have := List.any_eq_false.1 h b hb
        rw [ht] at this; exact absurd rfl this
    · simp only [hn, Bool.false_eq_true, ite_false] at h1
      simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h1
      obtain ⟨k, hk, ⟨h3, -⟩, h4⟩ := h1
      exact .inl ⟨k, hk, h3, h4⟩

-- Forms that BigQuery accepted: neither rule stands against them. What the rules refuse is in `Dml.filters_clauses` and `Dml.unfiltered_clauses`.
#guard
  let date : Ty := .simple "DATE"; let int : Ty := .simple "INT64"
  let d : Col := ⟨1, "t", "d", date⟩; let k : Col := ⟨2, "t", "k", int⟩; let k' : Col := ⟨4, "s", "k", int⟩; let d' : Col := ⟨3, "s", "d", date⟩
  let call (n : String) (as : List Expr) : Expr := .call (Build.fn ("GoogleSQL:" ++ n)) Build.boolT as
  let since := call "$greater_or_equal" [.col d false, .call (Build.fn "GoogleSQL:current_date") date []]
  let null := call "$is_null" [.col d false]
  let insert : Clause := ⟨.source, trueExpr, some [.col d' false, .col k' false]⟩
  let gone (e : Expr) : Clause := ⟨.target, e, none⟩
  let same : Clause := ⟨.both, trueExpr, some [.col d false, .col k false]⟩
  let merge (on : Expr) (cs : List Clause) : Command := .dml ⟨"p.raw.stock", [d, k], []⟩ (.merge (.table ⟨[d', k'], false, []⟩ "p.raw.news" "" [0, 1]) on cs)
  let never : Expr := .lit Build.boolT (.bool false) false 0
  let plain := call "$equal" [.col k' false, .col k false]; let both := call "$and" [since, plain]
  [merge never [insert, gone since], merge never [insert, gone (call "$or" [null, call "$not" [null]])], merge both [same, gone since], merge both [same, insert]].all (fun c =>
    c.sure [] "p.raw.stock" (some "d") && !c.unfiltered "p.raw.stock" (some "d")) &&
  [merge never [same], merge never [same, insert], merge never [same, insert, gone since], merge never [insert, gone never], .dml ⟨"p.raw.stock", [d, k], []⟩ (.delete never),
    merge plain [⟨.both, never, same.act⟩], merge plain [gone never], merge plain [⟨.both, since, same.act⟩],
    .dml ⟨"p.raw.stock", [d, k], []⟩ (.merge (.singleRow ⟨[], false, []⟩) both [same]),
    .assert ⟨[], .project ⟨[k'], false, []⟩ [(k', .subquery Build.boolT "EXISTS" [] none (.filter ⟨[d], false, []⟩ (.table ⟨[d], false, []⟩ "p.raw.stock" "" [0]) since))]
      (.singleRow ⟨[], false, []⟩), false⟩].all (fun c => c.sure [] "p.raw.stock" (some "d") && !c.unfiltered "p.raw.stock" (some "d"))

/-- 意味: 文 `c` が書くか、作るか、消すテーブルの名前。 -/
def Command.touched (c : Command) : List String := c.writes ++ c.dropped

/-- 意味: ここまでの文が書くか、作るか、消すテーブルの名前。同じ名前が何度入ってもよい。 -/
def Scope.touched (s : Scope) : List String := s.commands.flatMap Command.touched

/-- 意味: 文 `c` が読むか変えるテーブルのうち、スクリプトがそれまでに作ったものでないものと、パイプラインのテーブル（`Scope.target`）の名前と、`c` の組。`s` は、文の前に見えるもの。 -/
def Scope.visitsOf (s : Scope) (c : Command) : List (String × Command) :=
  (c.mentions.eraseDups.filter fun n => n == s.target || !(s.table? n).any (·.made)).map (·, c)

/-- 意味: 解析した文 `m` のどこかの `OPTIONS` の一覧に、同じ設定（大文字と小文字を区別しない）が 2 度書かれていれば、断る理由。 -/
def twiceReasons (m : Msg) : List ReadRefusal :=
  let twice (x : Msg) : Bool := !decide (((x.get? "option_list").getD []).filterMap fun | .msg o => some (((o.get? "name").getD []).map fun | .str n => n.toLower | _ => "") | _ => none).Nodup
  if tally (fun _ => false) twice m == 0 then [] else [.value "script" "OPTIONS" "an option that is written twice, which BigQuery refuses" "each option once"]

/-- The analyzer joins the lists of several SET OPTIONS of one ALTER TABLE into one list, so that only the text says how many there were.
BigQuery refuses more than one at every run ("ALTER TABLE supports only one SET OPTIONS action", observed 2026-12-26).

意味: テーブルの設定だけを変える ALTER TABLE の文 `sql` に、`SET OPTIONS` が 2 つ以上書かれていれば、断る理由。`m` は、文についての解析器の答え。文字列と注釈の中は数えない。 -/
def joinedReasons (sql : String) (m : Msg) : List ReadRefusal :=
  let ps := Lex.solid (Lex.lex sql.toList)
  if ((msgsOf "resolved_statement" m).flatMap (msgsOf "resolved_alter_table_set_options_stmt_node")).isEmpty ||
      ((ps.zip (ps.drop 1)).filter fun x => x.1.upper == "SET" && x.2.upper == "OPTIONS").length ≤ 1 then [] else
    [.value "script" "ALTER TABLE" uncombined.1 uncombined.2]

/-- A function of the user is replaced by its body before a default value is read, so that only the answer as it came shows the call. BigQuery refuses the call ("Function not found",
observed 2026-12-26).

意味: 解析した文 `m` の、列の既定の値に、組み込みの関数でない関数の呼び出しがあれば、断る理由。 -/
def undeclarableReasons (m : Msg) : List ReadRefusal :=
  let own (x : Msg) : Bool := x.type == "googlesql.ResolvedFunctionCallBaseProto" && !((oneMsg x "function").bind (·.get? "name")).any fun
    | [.str n] => n.startsWith "GoogleSQL:"
    | _ => false
  if tally (fun _ => false) (fun x => x.type == "googlesql.ResolvedColumnDefaultValueProto" && tally (fun _ => false) own x != 0) m == 0 then [] else
    [.value "script" "the default value" "of a column, with a function that is not built in: BigQuery refuses it at every run" "a constant or one of the functions that a default value can have"]

/-- The zone of partitions is written into the expression before it is read (`partitionZone`), so that only the answer as it came shows whether the author wrote one. BigQuery refuses
`DATE(ts, 'UTC')` and `TIMESTAMP_TRUNC(ts, DAY, 'UTC')` in `PARTITION BY` (observed 2026-12-26).

意味: 解析した文 `m` がテーブルを作り、その分割の式が BigQuery の文書にある形（`partitionForm`）でなければ、断る理由。 -/
def partitionReasons (m : Msg) : List ReadRefusal :=
  if tally (fun _ => false) (fun x => createTableTypes.contains x.type && !(msgsOf "partition_by_list" x).all partitionForm) m == 0 then [] else
    [.value "script" "PARTITION BY" "not a partition expression that Flowtract reads, or a column of another type"
      (partitionTexts ++ "; without a time zone. Partitions by the time of ingestion (_PARTITIONDATE, _PARTITIONTIME) are not read, also in a CREATE TABLE without a query, where BigQuery has them")]

/-- 意味: 文が使う、列の既定の値（`RawStmt.takes`）。読めない文では、無い。 -/
def Script.Item.takes (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : List Default := match it.raw env s m with
  | .ok r => r.1.takes s
  | .error _ => []

/-- 意味: 文 `it` が、どの実行でも、前までの実行が残した内容を読むテーブルを、無ければ作るとき、そのテーブル（`Scope.beginOf`）。ほかでは空。 -/
def Script.Item.begins (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : List String :=
  if s.opening.isEmpty then [] else match it.kind, it.gate, it.raw env s m with
  | .statement _, none, .ok (.create c, _) => if !s.idle c && s.opens c then [c.name] else []
  | _, _, _ => []

/-- 意味: 名前 `n` か、その過去の版が、前までの実行が残した内容を読むテーブル `o` を表すこと。 -/
def Opening.meantBy (o : Opening) (n : String) : Bool := current n == o.name || current n == o.past

/-- 意味: 解析器の答え `m` のどこかが挙げるテーブルで、前までの実行が残した内容を読み、最初の実行では無いかもしれないもの。`s` は、文の前に見えるもの。このスクリプトが、もう作ってあるもの（`Scope.begun`）は除く。 -/
def Scope.perhapsMissing (s : Scope) (m : Msg) : List Opening :=
  s.opening.filter fun o => !s.begun.contains o.name && (tablesOf m).any fun c => (tableNamed c).any o.meantBy

/-- **BigQuery looks for every table that a statement names, also where the statement then has nothing to do.** A command says which tables it reads, and what is read before the table is made is
refused later (`Scope.openFault?`, `Translate.begunFault?`). A table that no command of the statement reads would be forgotten, and with it the failure of a first run.

意味: 最初の実行では無いかもしれないテーブルを文が挙げるのに、文から読んだ `Command` のどれも、それを読まないために、文を断る理由。 -/
def Script.Item.unfound (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : List ReadRefusal :=
  match s.perhapsMissing m with
  | [] => []
  | os => match it.effect env s m with
    | .error _ => []
    | .ok x => (os.filter fun o => !x.1.any (·.mentions.any o.meantBy)).map fun o =>
        .value "script" "a statement" ("that has nothing to do and names the table " ++ o.name ++ ", which is not there in a first run: BigQuery looks for the table and the statement fails")
          ("the statement after a CREATE TABLE IF NOT EXISTS of " ++ o.name ++ " with its columns, in the same node")

/-- A DECLARE has one DEFAULT, which is computed once, so its value is one value in any case: leaving out `onceNotes` for these statements leaves out nothing that a
proof rests on. A user is not asked about a function that is not in the SQL they wrote.

意味: 文が、Flowtract が加えた宣言（`Adapter.addedDeclarations`）そのものであること。 -/
def Script.Item.added (it : Script.Item) : Bool := match it.kind with
  | .declare .. => Adapter.addedDeclarations.contains it.whole
  | _ => false

/-- **Which commands BigQuery gets.** Told by where they come from, not by their form: the saving and putting back of rows for a ROLLBACK, the new content of a table after an ALTER and the rows of a contract are written by
Flowtract in place of the statement, and the check of a declared key is an ASSERT with a column that no ASSERT of an author has (`keyColumn`; `keyChecks_unsent`, `commands_unkeyed`). What `Script.commands` and `operationCommands` add (`Adds`) comes later and is never among `cs`.
A statement that Flowtract writes for a condition or a RAISE (`Script.Item.aim`) and an ASSERT for the condition of a loop or the text of an EXECUTE IMMEDIATE stays: the expression is the author's, and BigQuery computes it.

意味: 文 `it` を読んで得た並び `cs` のうち、BigQuery が文として実行するもの。Flowtract が書いた、行の控えと戻し、ALTER の後の内容、契約の述べる行、宣言されたキーの確認は、無い。次の文の一部である計算も、次の文が同じ式を持つので、無い。`s` は文の前に見えるもの、`m` は解析器の答え。 -/
def Script.Item.sent (env : Env) (s : Scope) (it : Script.Item) (m : Msg) (cs : List Command) : List Command :=
  let written : Bool := match it.kind with
    | .transaction .. | .refill _ => true
    | _ => match it.raw env s m with
      | .ok (.alter .., _) => true
      | _ => false
  if written then [] else cs.filter fun c => !c.isBeside && !c.checksKey

/-- **One notion of the check of a declared key.** The theorems about scripts tell such a check by the function that writes it (`Scope.keyCheck`; `Adds.check`), `Script.Item.sent` by its mark. Whatever that function writes has the mark. -/
theorem keyCheck_marked {s : Scope} {t : ScopeTable} {k : TableKey} {c : Command} (h : s.keyCheck t k = some c) : c.checksKey = true := by
  unfold Scope.keyCheck Scope.checkOf at h
  split at h
  · cases h; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl

/-- 題名: 文の後に宣言されたキーを確かめる ASSERT は、BigQuery に送られる文に数えない

変数:
* `s`、`s'` — 文の前と後に見えるもの
* `cs` — 文がすること
* `env`、`r`、`it`、`m` — 文を読む設定と、その前に見えるものと、文と、解析器の答え -/
theorem keyChecks_unsent {s s' r : Scope} {cs : List Command} {env : Env} {it : Script.Item} {m : Msg} : it.sent env r m (s.keyChecks s' cs) = [] := by
  have own : ∀ c ∈ s.keyChecks s' cs, c.checksKey = true := by
    intro c hc
    unfold Scope.keyChecks at hc
    obtain ⟨t, -, h⟩ := List.mem_flatMap.1 hc
    obtain ⟨k, -, h⟩ := List.mem_filterMap.1 h
    repeat' split at h
    all_goals first | exact keyCheck_marked h | cases h
  have none : (s.keyChecks s' cs).filter (fun c => !c.isBeside && !c.checksKey) = [] := List.filter_eq_nil_iff.2 fun c hc => by simp [own c hc]
  unfold Script.Item.sent
  dsimp only
  rw [none, ite_self]

/-- **What a statement uses, whatever form it is written in.** The callees, the models and the tables are taken from the answer. The analyzer puts the body of a template in the place of a call, so there the answer
does not show the call; every template whose name stands in the statement counts (`namedIn`).

意味: 文 `it` が使うもののすべて。`m` は、解析器の答え。契約の述べる効果で置き換えた処理では、契約を引いた名前も。 -/
def Script.Item.uses (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : List Needed :=
  ((match it.kind with | .noted _ _ answered _ => answered.map Needed.outside | _ => []) ++ (namedIn s.templates it.sql).map (Needed.script ·.name) ++ neededOf env.spelling m).eraseDups

/-- 意味: 文 `it` が、実行されれば必ず作る関数と手続きの名前。条件の付いた文は、実行されないことがあるので、空。`m` は、解析器の答え。作ったものを消す文は、読めない。 -/
def Script.Item.makes (it : Script.Item) (m : Msg) : List String :=
  if it.gate.isSome then [] else (match it.kind with | .noted _ made _ _ => made | _ => []) ++ (creationsOf m).filterMap createdName?

/-- **What a statement of a script does.** `m` is the analyzer's answer to the request for `it.sql`, made with `s.extend`.

意味: スクリプトの文 1 つを、解析器の答え `m` から読む。`Command` の並び（ふつうは 1 つ）と、次の文の前に見えるものを返す。答えは文 `it` と、
見えるもの `s` と、解析器の答えだけで決まる。文が既定のタイムゾーンによりうるなら、その前提を `notes` に加える。`SET @@time_zone` の後では、タイムゾーンを書き入れて読むので、
既定が UTC であるという前提は無く、書き入れられない所があれば断る。DEFAULT の無い DECLARE（`ItemKind.blank`）は、NULL を入れるだけなので、タイムゾーンについて何も尋ねない。契約に無い列を渡す呼び出しと、計算のたびに新しい値を作る関数についての前提（`Env.claims`）も、Flowtract が加えた宣言（`Script.Item.added`）のほかでは加える。テーブルの名前の書き方は、どの文でも確かめる（`tableReasons`）。残る関数の本体が一時的な関数を呼ぶ文も断る（`Scope.shortLived`）。
トランザクションの中で、時刻の種類の違う関数を使う文も断る（`NowKind`）。作るか消すテーブルの名前が、前に作ったものと大文字と小文字だけで違う文も断る。絞り込みを要求すると分かっているテーブルを、BigQuery が断るとみなす形で読むか変える文も断る（`Scope.demandFault?`）。`hidesFlag` なら、どの文も断る。 -/
def Script.Item.read (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : V (List Command × Scope) :=
  let p := s.placed it.sql m
  withReasons (tableReasons it.sql m ++ (s.shortLived m ++ (twiceReasons m ++ (joinedReasons it.sql m ++ (undeclarableReasons m ++ (partitionReasons m ++ it.unfound env s m)))))) <| if hidesFlag m then
    refuse (.value "script" "a name" "a column with a name that Flowtract uses itself: a column of a table whose name contains flowtract_if_, flowtract_case_, flowtract_using_, flowtract_arg_ or flowtract_into_, or a column or a field of a STRUCT that is a parameter of EXECUTE IMMEDIATE and has no name of its own"
      "another name for the column of the table; a name for the parameter, as in SELECT @p AS q")
  else if (s.momentsAfter m).any (·.length > 1) then
    refuse (.value "script" "BEGIN TRANSACTION" "statements that use the current time in different ways: in a transaction CURRENT_TIMESTAMP, CURRENT_DATE and CURRENT_TIME give the time at which the transaction began, CURRENT_DATETIME the time at which the statement begins, and for a CAST with FORMAT the documents do not say it"
      "one of these ways in a transaction, for example DATETIME(CURRENT_TIMESTAMP()) in place of CURRENT_DATETIME()")
  else match if it.kind.blank then none else s.leftOpen? it.sql m p with
    | some what => refuse (.value "script" "SET @@time_zone" what "a time zone written in the constant or the call itself (of a function: in its body; in the default value of a column: the text or the date itself, not converted from a TIMESTAMP), or no SET @@time_zone in this script")
    | none => do
      let x ← it.effect env s m
      match ((firstOnlyCase? (x.2.tables.map (·.name) ++ x.2.dropped ++ x.2.ended)).map fun p => ReadRefusal.written (some p.2) p.1).or (s.demandFault? (it.sent env s m x.1)) with
      | some r => refuse r
      | none =>
        let after := x.2.unzoned
        let contracted (f : ScopeTemplate) : Bool := (lastingParts? f.name).isSome && env.contracted f.name
        let newest := after.functions.take (after.functions.length - s.functions.length)
        .ok (x.1, { after with
          within := after.within.map fun _ => (s.momentsAfter m).getD []
          undoing := it.undoing s
          awaited := if it.kind.lists then after.awaited else none
          visits := s.visits ++ (it.sent env s m x.1).flatMap s.visitsOf
          sure := s.sure ++ it.makes m
          met := s.met ++ (it.uses env s m).map (·, s.sure)
          opening := s.opening
          begun := s.begun ++ it.begins env s m
          commands := s.commands ++ x.1
          notes := after.notes ++ (if it.kind.blank then [] else s.environment it.sql m) ++ keyNotes m ++ (if it.added then [] else env.claims m) ++ (s.underZones it.kind.blank it.sql m ++ s.zoneKept it.kind.blank it.place it.sql m (it.takes env s m)) ++
            ((match after.templates.filter fun f => !s.templates.any (·.name == f.name) with
              | [] => (namedIn s.templates it.sql).map (templateNote ·.name)
              | made => (made.filter contracted).map (contractedNote ·.name)) ++
            newest.flatMap fun f => if (lastingParts? f).isSome && !after.funs.any (sameName ·.name f) && !(after.templates.filter (!contracted ·)).any (sameName ·.name f) then bodyNotes f (it.body.getD []) else [])
          templates := after.templates.filter (!contracted ·)
          folded := if makesFunction p && constantsDepend it.sql p then after.functions.take 1 ++ after.folded else after.folded
          codes := newest.map (·, it.whole, it.body) ++ after.codes })

/-! ## Nothing is lost -/

theorem refuse_passed {c : Prop} [Decidable c] {α β : Type} {r : ReadRefusal} {f : β → V α} {x : V α} {y : α}
    (h : (if c then refuse r >>= f else x) = .ok y) : ¬c ∧ x = .ok y := by
  split at h
  · cases h
  · exact ⟨‹_›, h⟩

/-- After the rows were exchanged, what is seen is what was seen before: only the notes grow, and the table is one of those that the processing has written. -/
theorem refilled_from {s : Scope} {columns : List String} {r : RawStmt} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope}
    (h : s.refilled columns r (r.commands s place joined) = .ok x) :
    ∃ notes given wrote, s.notes ⊆ notes ∧ x.2 = { s with notes, given, wrote } := by
  have relied (y : ScopeTable) (cols : List String) : ∃ notes, s.notes ⊆ notes ∧ s.relies y cols = { s with notes } := by
    unfold Scope.relies
    split
    · exact ⟨_, fun _ h => h, rfl⟩
    · exact ⟨_, List.subset_append_left _ _, rfl⟩
  unfold Scope.refilled at h
  split at h
  · split at h
    · cases h
    · obtain ⟨y, h1, h⟩ := bind_ok.1 h
      have hy : ∃ notes, s.notes ⊆ notes ∧ y.2 = { s with notes } := by
        unfold RawStmt.commands at h1
        dsimp only at h1
        obtain ⟨_, -, h1⟩ := bind_ok.1 h1
        obtain ⟨-, h1⟩ := refuse_passed h1
        split at h1
        · obtain ⟨_, -, h1⟩ := bind_ok.1 h1
          cases h1; exact relied ..
        · obtain ⟨_, -, h1⟩ := bind_ok.1 h1
          cases h1; exact relied ..
        · cases h1
      obtain ⟨n, hn, e⟩ := hy
      split at h
      · split at h
        · split at h <;> cases h
          exact ⟨n, _, _, hn, by rw [e]⟩
        · cases h
      · cases h
  · cases h

/-- Everything that a statement which was read has passed.

意味: 読めた文 `it` について確かめてあること。`os` は、変数と関数の呼び出しを残し、条件をまだ付けていない文、`ds` は、呼ぶ関数の定義、`raw` は、書き直した文で、条件をまだ付けて
いないもの、`ws` は、`os` に条件を付けたもの、`z` は、文がすることと、次の文の前に見えるもの。 -/
structure Script.Item.Passed (env : Env) (s : Scope) (it : Script.Item) (m : Msg) (os : List Original) (ds : List (String × FunDef)) (raw ws : List Original) (z : List Original × Scope) : Prop where
  steps : it.steps env s m (it.raw env s) = .ok (raw, z.2)
  original : it.original env s m = .ok (os, ds)
  behind : it.behind s raw = .ok z.1
  gated : it.behind s os = .ok ws
  rewritten : s.rewritten z.2 it.hides ds ws z.1 = true
  closed : Script.closed (z.1.map Original.command) = true
  aimed : it.aimed s os = true
  inner : s.innerB env z.2 (unplaced (s.placed it.sql m)) = true
  called : s.calledB env z.2 (unplaced (s.placed it.sql m)) = true
  follows : Script.Item.follows s os = true
  holds : it.gate ≠ none → s.Holds z.2
  keyed : s.keysFollow z.2 (z.1.map Original.command) = true

/-- A condition leaves a statement that does nothing as it is, and takes no statement away. -/
theorem behind_nil {s : Scope} {it : Script.Item} {os : List Original} (h : it.behind s os = .ok []) : os = [] := by
  unfold Script.Item.behind at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases os with
    | nil => rfl
    | cons o os =>
      have h := Except.ok.inj h
      rw [List.flatMap_cons, List.append_eq_nil_iff] at h
      cases o with
      | set a =>
        have h := h.1
        dsimp only [Scope.declaresUnder] at h
        split at h
        · cases h
        · split at h <;> cases h
      | _ => cases h.1
  · exact List.map_eq_nil_iff.1 (Except.ok.inj h)

theorem effect_passed {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} (h : it.effect env s m = .ok y) :
    ∃ os ds raw ws z, it.Passed env s m os ds raw ws z ∧ y = (z.1.map Original.command, z.2) := by
  unfold Script.Item.effect at h
  obtain ⟨⟨raw, s'⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨os, ds⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨bs, h3, h⟩ := bind_ok.1 h
  obtain ⟨ws, h4, h⟩ := bind_ok.1 h
  obtain ⟨c2, h⟩ := refuse_passed h
  obtain ⟨c3, h⟩ := refuse_passed h
  obtain ⟨c4, h⟩ := refuse_passed h
  obtain ⟨c5, h⟩ := refuse_passed h
  obtain ⟨c6, h⟩ := refuse_passed h
  obtain ⟨c7, h⟩ := refuse_passed h
  obtain ⟨c8, h⟩ := refuse_passed h
  obtain ⟨-, h⟩ := refuse_passed h
  obtain ⟨c9, h⟩ := refuse_passed h
  exact ⟨os, ds, raw, ws, (bs, s'), ⟨h1, h2, h3, h4, Bool.not_eq_false _ ▸ c2, Bool.not_eq_false _ ▸ c3, Bool.not_eq_false _ ▸ c4, Bool.not_eq_false _ ▸ c5,
    Bool.not_eq_false _ ▸ c6, Bool.not_eq_false _ ▸ c7, fun hg => by
      obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 hg
      exact Scope.holdsB_ok (by simpa [hg] using c8), Bool.not_eq_false _ ▸ c9⟩, (Except.ok.inj h).symm⟩

/-- What is seen after a statement is what its steps leave, without the values that an earlier time zone may have made and with more notes. -/
theorem read_passed {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    ∃ os ds raw ws z, it.Passed env s m os ds raw ws z ∧ ∃ within undoing notes, ∃ kept : List String × List (String × String × Option BodyNames), ∃ templates, z.2.unzoned.notes ⊆ notes ∧ templates ⊆ z.2.unzoned.templates ∧ x = (z.1.map Original.command, { z.2.unzoned with
      within, undoing, awaited := if it.kind.lists then z.2.unzoned.awaited else none, notes, folded := kept.1, codes := kept.2, templates, visits := s.visits ++ (it.sent env s m (z.1.map Original.command)).flatMap s.visitsOf, sure := s.sure ++ it.makes m, met := s.met ++ (it.uses env s m).map (·, s.sure)
      opening := s.opening, begun := s.begun ++ it.begins env s m
      commands := s.commands ++ z.1.map Original.command }) := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  obtain ⟨os, ds, raw, ws, z, h3, rfl⟩ := effect_passed h1
  split at h2
  · cases h2
  cases h2
  exact ⟨os, ds, raw, ws, z, h3, _, _, _, (_, _), _, fun t ht => by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl ht)))), fun _ h => (List.mem_filter.1 h).1, rfl⟩

/-- 題名: 文を読むと、それまでの文が読むか変えるテーブルに、この文のものが加わる。BigQuery に送られない、Flowtract の書いた文のものは、加わらない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem item_visits {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    x.2.visits = s.visits ++ (it.sent env s m x.1).flatMap s.visitsOf := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  rfl

/-- **No missing table is forgotten.**

題名: 読めた文が挙げるどのテーブルも、最初の実行では無いかもしれないなら、このスクリプトがもう作ってあるか、文から読んだ `Command` のどれかが読む

「最初の実行では無いかもしれないテーブル」は、前までの実行が残した内容を読むテーブル（`Scope.opening`）。挙げるのは、解析器の答えのどの深さでもよく、必ず何もしない CREATE TABLE IF NOT EXISTS の中の問い合わせと LIKE、COPY、CLONE も含む。

述べていないこと: GRANT が挙げる対象。それが在ることは、外で確認する前提に挙げる（`RawStmt.passedNotes`）。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの
* `c` — 答えの中の、テーブルを挙げる所
* `n` — そこに挙げられた名前。例: `p.mart.final (before)`
* `o` — 前までの実行が残した内容を読むテーブル。例: `p.mart.final` -/
theorem item_finds {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) {c : Msg} (hc : c ∈ tablesOf m) {n : String}
    (hn : tableNamed c = some n) {o : Opening} (ho : o ∈ s.opening) (hm : o.meantBy n = true) : o.name ∈ s.begun ∨ ∃ k ∈ x.1, ∃ n' ∈ k.mentions, o.meantBy n' = true := by
  by_cases hb : o.name ∈ s.begun
  · exact .inl hb
  refine .inr ?_
  have hr := (withReasons_ok.1 h).1
  have hu : it.unfound env s m = [] := by
    have := (List.append_eq_nil_iff.1 hr).2
    exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 this).2).2).2).2).2
  have hp : o ∈ s.perhapsMissing m := by
    refine List.mem_filter.2 ⟨ho, Bool.and_eq_true_iff.2 ⟨by simpa using hb, List.any_eq_true.2 ⟨c, hc, by rw [hn]; exact hm⟩⟩⟩
  obtain ⟨y, hy, e⟩ : ∃ y, it.effect env s m = .ok y ∧ x.1 = y.1 := by
    unfold Script.Item.read at h
    replace h := (withReasons_ok.1 h).2
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨y, h1, h2⟩ := bind_ok.1 h
    split at h2
    · cases h2
    cases h2
    exact ⟨y, h1, rfl⟩
  unfold Script.Item.unfound at hu
  split at hu
  · rename_i e0; rw [e0] at hp; cases hp
  rw [hy] at hu
  have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 hu) o hp
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true] at this
  exact e ▸ this

theorem item_begun {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    x.2.begun = s.begun ++ it.begins env s m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  rfl

theorem item_adds {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    x.2.commands = s.commands ++ x.1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  rfl

/-- 題名: 文を読むと、それまでの文が使うものに、この文の使うもののすべてが、文の前に確かに作られた関数と手続きの名前とともに加わり、確かに作られたものには、この文が必ず作るものが加わる

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem item_met {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    x.2.met = s.met ++ (it.uses env s m).map (·, s.sure) ∧ x.2.sure = s.sure ++ it.makes m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  exact ⟨rfl, rfl⟩

theorem item_touched {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    x.2.touched = s.touched ++ x.1.flatMap Command.touched := by
  unfold Scope.touched
  rw [item_adds h, List.flatMap_append]

/-- 題名: 読めた文は、絞り込みを要求すると分かっているテーブルを、BigQuery が断るとみなす形（`Command.unfiltered`）では、読みも変えもしない

行を変える文の形は、`Dml.unfiltered_clauses` が句ごとに述べる。

述べていないこと: 設定だけが要求を書くテーブル。それについては、すべてのノードを読んだ後に調べる（`Translate.step_merge_filtered`）。Flowtract が書いた、BigQuery に送られない文（`Script.Item.sent`）。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの
* `t` — スクリプトの CREATE TABLE が要求を付けたテーブル
* `c` — 文のすることのうち、BigQuery に送られるもの -/
theorem item_filtered {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) {t : ScopeTable} (ht : t ∈ s.tables)
    (hf : t.filtered = some true) {c : Command} (hc : c ∈ it.sent env s m x.1) : c.unfiltered t.name t.splitColumn = false := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  split at h2
  · cases h2
  rename_i h3
  cases h2
  have h3 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (Option.or_eq_none_iff.1 h3).2) t ht
  refine Bool.eq_false_iff.2 fun hu => h3 ?_
  rw [hf]
  exact Bool.and_eq_true_iff.2 ⟨rfl, List.any_eq_true.2 ⟨c, hc, hu⟩⟩

/-- 題名: 読めた文は、変数と関数の呼び出しを残したままの文に、IF や CASE の分岐の中なら条件を付けたものの、変数を読む所と呼び出しだけを書き直したものだと確かめてある。手続きの本体の文は、呼び出し側の変数を読んでいない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem item_rewritten {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    ∃ os ds ws bs, it.original env s m = .ok (os, ds) ∧ it.behind s os = .ok ws ∧ s.rewritten x.2 it.hides ds ws bs = true ∧ x.1 = bs.map Original.command := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  refine ⟨os, ds, ws, z.1, p.original, p.gated, ?_, rfl⟩
  have h1 := p.rewritten
  unfold Scope.rewritten Scope.types at h1 ⊢
  rwa [← Scope.unzoned_vars z.2] at h1

/-- 題名: 一部の道でだけ実行する文を読んでも、後の文の読み方を決めるものは変わらない

変わらないのは、テーブルの列、NOT NULL、長さ、既定の値、分割と期限、作ったか消したテーブル、関数、手続き、既定のタイムゾーンである。変わってよいのは、変数と、外で確かめることの一覧である。後の文は、その文が実行されなかった
道でも正しい読み方で読まれる。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem gated_holds {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) (hg : it.gate ≠ none) :
    x.2.target = s.target ∧ x.2.tables = s.unzoned.tables ∧ x.2.dropped = s.dropped ∧ x.2.ended = s.ended ∧ x.2.funs = s.funs ∧ x.2.templates ⊆ s.templates ∧
      x.2.functions = s.functions ∧ x.2.procedures = s.procedures ∧ x.2.fading = s.fading ∧ x.2.replaced = s.replaced ∧ x.2.zone = s.zone := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, ht, rfl⟩ := read_passed h
  have q := p.holds hg
  have hz : z.2.unzoned = { z.2 with tables := s.unzoned.tables } := by
    have e : z.2 = { z.2 with tables := s.tables } := by rw [← q.tables]
    cases hn : s.zone with
    | none => rw [show s.unzoned = s by simp [Scope.unzoned, hn], show z.2.unzoned = z.2 by simp [Scope.unzoned, q.zone.trans hn]]; exact e
    | some _ => simp only [Scope.unzoned, q.zone, hn, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, q.tables]
  rw [hz] at ht ⊢
  exact ⟨q.target, rfl, q.dropped, q.ended, q.funs, q.templates ▸ ht, q.functions, q.procedures, q.fading, q.replaced, q.zone⟩

/-- 題名: 読めた文が作った関数の本体は、書かれた本体の中の呼び出しだけを置き換えたものだと確かめてある。書かれたとおりの本体に許される結果は、どれも、置き換えた本体に許される。本体が SQL でない関数は、契約の相手を、すべての引数で呼び出すだけである

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの
* `f` — 関数
* `kept` — 書かれた本体。中の呼び出しは、呼び出しのまま残る
* `call` — 契約の相手の名前と番号 -/
theorem item_inner {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {f : ScopeFun} (h : it.read env s m = .ok x) (hf : f ∈ x.2.funs) (hn : f ∉ s.funs) :
    (∃ kept, functionBody? (s.withCalls env (unplaced (s.placed it.sql m))).1 = some kept ∧
      f.Follows env env.withVariables kept (s.withCalls env (unplaced (s.placed it.sql m))).2) ∨
    (functionBody? (s.withCalls env (unplaced (s.placed it.sql m))).1 = none ∧
      ∃ call, f.body = codeBody call (f.params.map (·.1)) (f.params.map (·.2)) f.type) := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h7 := p.inner
  have e : z.2.unzoned.funs = z.2.funs := by simp only [Scope.unzoned]; split <;> rfl
  have h8 := List.all_eq_true.1 h7 f (e ▸ hf)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h8
  cases h9 : functionBody? (s.withCalls env (unplaced (s.placed it.sql m))).1 with
  | none =>
    rw [h9] at h8
    obtain ⟨c, -, h8⟩ := List.any_eq_true.1 (h8.resolve_left hn)
    obtain ⟨call, -, h8⟩ := (Option.any_eq_true _ _).1 h8
    exact .inr ⟨rfl, call, of_decide_eq_true h8⟩
  | some b =>
    rw [h9] at h8
    exact .inl ⟨b, rfl, ScopeFun.inner_permits (h8.resolve_left hn)⟩

/-- 意味: 定義 `ds` が、残した呼び出し `sites` の定義と、その後ろに並ぶ、見えていた関数 `fs` の、書かれた定義（`ownedDefs`）からなること。呼び出しの定義は、`sites` に順に対応し、名前が互いに違い、
どの関数の名前とも違う。どれも、`fs` のどれかの呼び出しで、名前からその関数が分かり、定義の意味が、その関数の意味（`CallSite.Means`）である。タイムゾーンが決まっていなければ、定義は、その関数の、
書かれた定義の、列の番号を付け替えただけのものである。 -/
def SitesMean (env : Env) (fs : List ScopeFun) (zone : Option ZoneSet) (sites : List CallSite) (ds : List (String × FunDef)) : Prop :=
  ∃ ks, ds = ks ++ ownedDefs env fs ∧ (ks.map (·.1)).Nodup ∧ ks.map (·.1) = sites.map (·.name) ∧
    ∀ s ∈ sites, s.From fs zone ∧ s.namedB (sites.map (·.name)) = true ∧ ∃ d, (s.name, d) ∈ ks ∧ s.Means env d ∧ (s.zone = none → ∃ e π, s.fn.written env = .ok e ∧ d = e.renumber π)

theorem sites_mean {env : Env} {n : Nat} {fs : List ScopeFun} {zone : Option ZoneSet} {sites : List CallSite} {ds : List (String × FunDef)} (h : sitesB env n sites = true)
    (hf : ∀ s ∈ sites, s.From fs zone) (hd : mapV (·.definition env) sites = .ok ds) : SitesMean env fs zone sites (ds ++ ownedDefs env fs) := by
  simp only [sitesB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have e : ds.map (·.1) = sites.map (·.name) := mapV_same (fun s x hx => by
    unfold CallSite.definition at hx
    obtain ⟨_, _, hx⟩ := bind_ok.1 hx
    obtain ⟨_, _, hx⟩ := bind_ok.1 hx
    cases hx; rfl) hd
  refine ⟨ds, rfl, e ▸ h.1.1, e, fun s hs => ⟨hf s hs, h.2 s hs, ?_⟩⟩
  obtain ⟨d, h1, h2⟩ := CallSite.stated_means (h.1.2 s hs)
  obtain ⟨b, h3, h4⟩ := mapV_to hd s hs
  rw [h1] at h4
  cases h4
  exact ⟨d, h3, h2, fun hz => CallSite.stated_same (h.1.2 s hs) hz h1⟩

/-- **Every call of a function of the script that is replaced means what the function means.** `item_rewritten` says that the statement with the bodies put in permits what the statement with the
calls permits, by the definitions `ds`; this says that each of these definitions is the body of the function, on parameters of the types that the arguments have, under the default time zone that
the script set (`Meaning.under`). The calls are those that the rules of this specification replace; a function that the analyzer expands itself (an argument of ANY TYPE, a query in the body) is not among
them. The body meant is `ScopeFun.body`: its TIMESTAMP constants were turned back into calls before (`Scope.placed`, `statedExpr`), which is no part of this theorem.

題名: 読めた文の、スクリプトの関数の呼び出しで、この仕様の規則が置き換えるもののどれでも、置いた本体は、呼ばれる関数を、引数の値と、スクリプトが決めた既定のタイムゾーンで計算したものと同じ意味である

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem item_called {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    ∃ os ds ws bs, it.original env s m = .ok (os, ds) ∧ it.behind s os = .ok ws ∧ s.rewritten x.2 it.hides ds ws bs = true ∧ x.1 = bs.map Original.command ∧
      SitesMean env s.funs (if makesFunction (unplaced (s.placed it.sql m)) then none else s.zone) (s.withCalls env (unplaced (s.placed it.sql m))).2 ds := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  refine ⟨os, ds, ws, z.1, p.original, p.gated, ?_, rfl, ?_⟩
  · have h1 := p.rewritten
    unfold Scope.rewritten Scope.types at h1 ⊢
    rwa [← Scope.unzoned_vars z.2] at h1
  · have h1 := p.called
    rw [Scope.calledB, Bool.and_eq_true] at h1
    have h2 := p.original
    unfold Script.Item.original Script.Item.originalBy at h2
    obtain ⟨_, _, h2⟩ := bind_ok.1 h2
    obtain ⟨_, h3, h2⟩ := bind_ok.1 h2
    obtain ⟨_, h2⟩ := refuse_passed h2
    cases h2
    exact sites_mean h1.1 (keptCalls_from _ _ _ _) h3

/-- The definition by which `item_inner` speaks of a new function is the one by which `item_called` speaks of its calls.

題名: 読めた文が作った関数の本体は、後の呼び出しを述べる定義（`ScopeFun.written`）と同じ番号の引数の上で、書かれた本体と比べてある

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの
* `f` — 関数
* `kept` — 書かれた本体 -/
theorem item_written {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {f : ScopeFun} {kept : Msg} (h : it.read env s m = .ok x) (hf : f ∈ x.2.funs)
    (hn : f ∉ s.funs) (hk : functionBody? (s.withCalls env (unplaced (s.placed it.sql m))).1 = some kept) : f.stated env (freeAfter kept f.body) f.body = f.written env := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have e : z.2.unzoned.funs = z.2.funs := by simp only [Scope.unzoned]; split <;> rfl
  have h1 := p.called
  rw [Scope.calledB, Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 f (e ▸ hf)
  rw [hk] at h2
  simp only [Bool.or_eq_true, decide_eq_true_eq, hn, false_or, Option.all_some] at h2
  unfold ScopeFun.written freeAfter
  rw [Nat.max_eq_right h2]

/-- **The two replacements together**, where the script has set no time zone: the calls inside the body of a function, when the function was made, and later the call of the function itself. Under a
time zone they are proved one by one (`item_inner`, `item_called`) and not joined: that needs the fact that one more column, which nothing reads, changes no outcome of a body. `M` is a meaning in which no call
of the engine or of external processing fails in one of its parts alone (`Meaning.Whole`), as in `item_inner`; every meaning the goals are made with is one (`meaning_whole`).

題名: スクリプトがタイムゾーンを決めていないとき、関数の書かれたとおりの本体に許される結果は、どれも、後の呼び出しの代わりに置いた本体にも許される

書かれたとおりの本体の中の呼び出しは、呼び出しのまま残り、引数を計算してから、その値の上で、呼ばれる関数の本体を計算する。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 関数を作る文の前に見えるもの
* `it` — 関数を作る文
* `m` — 解析器の答え
* `x` — 関数を作る文がすることと、次の文の前に見えるもの
* `kept` — 書かれた本体
* `c` — 後の文の、関数の呼び出し
* `d` — その呼び出しの代わりに置いた本体の定義 -/
theorem item_inner_called {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {kept : Msg} {c : CallSite} {d : FunDef} (h : it.read env s m = .ok x)
    (hf : c.fn ∈ x.2.funs) (hn : c.fn ∉ s.funs) (hk : functionBody? (s.withCalls env (unplaced (s.placed it.sql m))).1 = some kept) (hz : c.zone = none) (hd : c.Means env d) :
    ∃ k ds, c.fn.stated env.withVariables (freeAfter kept c.fn.body) kept = .ok k ∧ mapV (·.definition env) (s.withCalls env (unplaced (s.placed it.sql m))).2 = .ok ds ∧
      ∀ (M : Meaning) [M.Whole] (vs : List Core.Value) (res : Except Core.Err Core.Value), k.Ev (M.reading ⟨fun _ => none, ds⟩) vs res → d.Ev M vs res := by
  unfold CallSite.Means at hd
  rw [hz] at hd
  obtain ⟨e, h1, h2⟩ := hd
  rcases item_inner h hf hn with ⟨b, h3, h4⟩ | ⟨h3, -⟩
  · rw [hk] at h3; cases h3
    obtain ⟨k, ds, h5, h6, h7⟩ := h4 e ((item_written h hf hn hk).trans h1)
    exact ⟨k, ds, h5, h6, fun M _ vs res hv => (h2 M vs res).2 (h7 M vs res hv)⟩
  · rw [hk] at h3; cases h3

/-- 題名: 条件か RAISE のために Flowtract が書いた文は、読めたなら、その役目のとおりの形の 1 つの文だと確かめてある

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの
* `a` — 文の役目 -/
theorem item_aimed {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {a : Aim} (h : it.read env s m = .ok x) (ha : it.aim = some a) :
    ∃ o ds b, it.original env s m = .ok ([o], ds) ∧ a.named (fun n => (s.var? n).map (·.table)) = some b ∧ (o.aimed b).isSome = true := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h5 := p.original
  have h7 := p.aimed
  simp only [Script.Item.aimed, ha, Option.all_some] at h7
  cases h8 : a.named (fun n => (s.var? n).map (·.table)) with
  | none => rw [h8] at h7; cases h7
  | some b =>
    rw [h8] at h7
    simp only [Option.any_some] at h7
    split at h7
    · exact ⟨_, ds, b, h5, rfl, h7⟩
    · cases h7

/-- 題名: スクリプトの読めた文 1 つから来る並びは、次の文の一部である計算では終わらない

だから、書かれた文の番号（`Script.numbers`）は、違う文から来るものを 1 つにしない（`Script.numbers_apart`）。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem item_closed {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) : Script.closed x.1 = true := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  exact p.closed

/-- 題名: スクリプトの読めた文が読むか書くどのテーブルの名前も、解析器がその所で見つけたテーブルの名前と、大文字と小文字まで同じに書かれている

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem item_tables {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    ∀ c ∈ tablesOf m, TableNamed it.sql m c := tables_ok (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).1

/-- 題名: 読めた文の答えは、場所、書き方だけを表す印、既定値の項目を除き、引数の型がすべて書かれていて本体に問い合わせの無い関数の呼び出しを本体に、変数を読む式をテーブルを読む式に置き換え、既定のタイムゾーンを書き入れれば、読んだものから書き戻したものと一致する

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ文
* `joined` — ソースの行に値を足す変数のテーブル -/
theorem raw_written {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : RawStmt} {joined : List (Col × String)}
    (h : it.raw env s m = .ok (r, joined)) : eraseMsg (s.readable it.kind.assigns it.kind.takesFields (unplaced (s.placed it.sql m))).1 = (rawRule (it.readAs env s m)).write r := by
  obtain ⟨r', h1, h2⟩ := map_ok.1 (withReasons_ok.1 h).2
  cases h2
  have := (rawRule (it.readAs env s m)).sound _ _ h1
  rwa [Plain.eq r] at this

/-- 題名: DEFAULT の無い DECLARE のほかの文が、`SET @@time_zone` の後の文として読めたなら、そのタイムゾーンを書き入れた答えには、既定のタイムゾーンによりうる定数も、組み込みの関数の呼び出しも、型の変換も残っておらず、加わる前提は、文字列で書いた DATETIME についてのものだけである

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `z` — スクリプトが決めたタイムゾーン
* `r` — 読んだ結果 -/
theorem read_settled {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {z : ZoneSet} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (hz : s.zone = some z) (hb : it.kind.blank = false) (hf : makesFunction (s.placed it.sql m) = false) :
    (∀ l ∈ literals (withoutOptions (s.placed it.sql m)), literalDepends it.sql l = false) ∧
      (∀ c ∈ callsOf (nowOnly (s.zoned (unplaced (s.placed it.sql m)))), isBuiltIn c = true → callDepends c = false) ∧
      (∀ c ∈ castsOf (nowOnly (s.zoned (unplaced (s.placed it.sql m)))), castStamped c = true → (oneMsg c "time_zone").isSome = true) ∧
      structDepends it.sql m = false ∧ s.environment it.sql m = datetimeNotes it.sql m := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hl
        rw [hb] at hl
        simp only [Bool.false_eq_true, ite_false] at hl
        unfold Scope.leftOpen? at hl
        simp only [hz, Option.isNone_some, Bool.false_eq_true, ite_false, hf, Bool.not_false, Bool.true_and] at hl
        split at hl
        · cases hl
        · split at hl
          · cases hl
          · rename_i hlit
            split at hl
            · cases hl
            rename_i hst
            split at hl
            · cases hl
            split at hl
            · cases hl
            · rename_i ho
              obtain ⟨h1, h2⟩ := leftOpen_none (by simpa using ho)
              exact ⟨by simpa using hlit, h1, h2, by simpa using hst, by simp [Scope.environment, hz]⟩

/-- 題名: DEFAULT の無い DECLARE のほかの文が、スクリプトが既定のタイムゾーンをまだ決めていない文として読めて、既定が UTC であるという前提が加わらなければ、その文は `@@time_zone` を読まず、関数の呼び出し、型の変換、定数のどれも、既定のタイムゾーンによりうるものに当たらない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem read_unnoted {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (hz : s.zone = none) (hb : it.kind.blank = false) (hf : makesFunction (s.placed it.sql m) = false) (hn : zonePremise ∉ r.2.notes) :
    readsZone m = false ∧ codeDepends (s.zoned (unplaced (s.placed it.sql m))) = false ∧
      (∀ l ∈ literals (s.placed it.sql m), literalDepends it.sql l = false) ∧ structDepends it.sql (s.placed it.sql m) = false := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨y, h1, h2⟩ := bind_ok.1 h
        split at h2
        · cases h2
        · cases h2
          have hn : zonePremise ∉ s.environment it.sql m := fun hm => hn (by simp only [hb, Bool.false_eq_true, ite_false, List.mem_append]; exact .inl (.inl (.inl (.inl (.inr hm)))))
          have hc : (constantsDepend it.sql (s.placed it.sql m) ||
              (readsZone m || codeDepends (s.zoned (unplaced (s.placed it.sql m))))) = false := by
            refine Bool.eq_false_iff.2 fun hc => hn ?_
            unfold Scope.environment
            simp only [hz, hf, Option.isNone_none, Bool.true_and, Bool.not_false, hc, ite_true]
            exact List.mem_append_left _ (List.mem_singleton.2 rfl)
          simp only [Bool.or_eq_false_iff] at hc
          exact ⟨hc.2.1, hc.2.2, constantsDepend_none hc.1⟩

/-- 補助定理: `SET @@time_zone` の前の文について、既定が UTC であるという前提が要らなければ、文は `@@time_zone` を読まず、関数の呼び出し、型の変換、定数のどれも、既定のタイムゾーンによりうるものに当たらない。 -/
theorem environment_unnoted {s : Scope} {sql : String} {m : Msg} (hz : s.zone = none) (hf : makesFunction (s.placed sql m) = false)
    (hn : zonePremise ∉ s.environment sql m) :
    readsZone m = false ∧ codeDepends (s.zoned (unplaced (s.placed sql m))) = false ∧
      (∀ l ∈ literals (s.placed sql m), literalDepends sql l = false) ∧ structDepends sql (s.placed sql m) = false := by
  have hc : (constantsDepend sql (s.placed sql m) || (readsZone m || codeDepends (s.zoned (unplaced (s.placed sql m))))) = false := by
    refine Bool.eq_false_iff.2 fun hc => hn ?_
    unfold Scope.environment
    simp only [hz, hf, Option.isNone_none, Bool.true_and, Bool.not_false, hc, ite_true]
    exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  simp only [Bool.or_eq_false_iff] at hc
  exact ⟨hc.2.1, hc.2.2, constantsDepend_none hc.1⟩

/-- **A DECLARE without DEFAULT takes nothing but types from the answer**, so no constant that the analyzer computed gets into it.

題名: DEFAULT の無い DECLARE が何をするかは、解析器の答えの列の名前と型だけで決まり、答えの中の定数にも、ほかの式にも、答えの読み方にもよらない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文。例: `DECLARE ts TIMESTAMP`
* `m`、`m'` — 解析器の答え 2 つ。列の名前と型が同じもの
* `read`、`read'` — 答えの読み方 2 つ -/
theorem steps_blank {env : Env} {s : Scope} {it : Script.Item} {m m' : Msg} {read read' : Msg → V (RawStmt × List (Col × String))} (hb : it.kind.blank = true)
    (h : outputColumns? m = outputColumns? m') : it.steps env s m read = it.steps env s m' read' := by
  unfold Script.Item.steps
  cases hk : it.kind with
  | declare names v => cases v with
    | false => simp only [h]
    | true => simp [ItemKind.blank, hk] at hb
  | _ => simp [ItemKind.blank, hk] at hb

/-- 補助定理: 読めた文の後の記録には、DEFAULT の無い DECLARE のほかでは、実行環境について確かめることがすべてあり、どの文でも、`underZone` の記録がすべてある。 -/
theorem item_environment {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    (it.kind.blank = false → s.environment it.sql m ⊆ r.2.notes) ∧ s.underZones it.kind.blank it.sql m ⊆ r.2.notes := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  split at h2
  · cases h2
  · cases h2
    refine ⟨fun hb t ht => ?_, fun t ht => ?_⟩ <;> simp only [List.mem_append]
    · exact .inl (.inl (.inl (.inl (.inr (by simpa only [hb, Bool.false_eq_true, ite_false] using ht)))))
    · exact .inl (.inr (.inl ht))

/-- 題名: 読めた文の後の記録には、Flowtract が加えた宣言のほかでは、契約に無い列と、計算のたびに新しい値を作る関数についての前提が、すべてある

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文。例: `INSERT INTO t SELECT RAND()`
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_claims {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (ha : it.added = false) : env.claims m ⊆ r.2.notes := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  split at h2
  · cases h2
  · cases h2
    intro t ht
    simp only [List.mem_append]
    exact .inl (.inl (.inr (by simpa only [ha, Bool.false_eq_true, ite_false] using ht)))

theorem Default.unzoned_twice (d : Default) : d.unzoned.unzoned = d.unzoned := by
  cases d with
  | expr k v =>
    by_cases h : (Default.expr k v).unzoned = .expr k v
    · rw [h, h]
    · unfold Default.unzoned at h ⊢
      dsimp only at h ⊢
      split at h
      · rename_i hc; rw [ite_eq_left hc]
      · exact absurd rfl h
  | _ => rfl

/-- 題名: `SET @@time_zone` の後では、文が書いてよいテーブルの列の既定の値に、既定のタイムゾーンによりうる関数、型の変換、TIMESTAMP の定数は残っていない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果
* `t` — 文の後に見えるテーブル
* `d` — その列の既定の値 -/
theorem read_unzoned {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) (hz : r.2.zone.isSome = true)
    {t : ScopeTable} (ht : t ∈ r.2.tables) {d : Default} (hd : d ∈ t.defaults) : d.unzoned = d := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  split at h2
  · cases h2
  · cases h2
    dsimp only at hz ht
    unfold Scope.unzoned at hz ht
    split at hz
    · rename_i hn; rw [Option.isNone_iff_eq_none] at hn; rw [hn] at hz; cases hz
    · rename_i hn
      rw [ite_eq_right hn] at ht
      obtain ⟨t', -, rfl⟩ := List.mem_map.1 ht
      obtain ⟨d', -, rfl⟩ := List.mem_map.1 hd
      exact d'.unzoned_twice

/-- 題名: 既定のタイムゾーンを変えたかもしれない処理が記録されていて、読めた文の値か、文が使う列の既定の値が、既定のタイムゾーンによりうるなら、その処理がタイムゾーンを変えないという前提が挙がる

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem read_kept {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) (hb : it.kind.blank = false)
    (ha : s.unsettled ≠ []) (hd : (∃ p ∈ zonePremises, p ∈ ({ s with zone := none } : Scope).environment it.sql m) ∨ ∃ d ∈ it.takes env s m, d.mayMove = true) :
    zoneKeptNote it.place s.unsettled.eraseDups ∈ r.2.notes := by
  have hk : zoneKeptNote it.place s.unsettled.eraseDups ∈ s.zoneKept it.kind.blank it.place it.sql m (it.takes env s m) := by
    have e : zonePremises.any (({ s with zone := none } : Scope).environment it.sql m).contains || (it.takes env s m).any Default.mayMove := by
      rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
      exact hd.imp_left fun ⟨p, h1, h2⟩ => ⟨p, h1, List.contains_iff_mem.2 h2⟩
    have ha : s.unsettled.isEmpty = false := by cases hs : s.unsettled with
      | nil => exact absurd hs ha
      | cons _ _ => rfl
    unfold Scope.zoneKept
    rw [hb, ha, e]
    exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  split at h2
  · cases h2
  · cases h2
    simp only [List.mem_append]
    exact .inl (.inr (.inr hk))

/-- 題名: `SET @@time_zone` の後の文として読めたなら、文が読むどのテーブルやビューにも、そのタイムゾーンの下で読むという記録が残る

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果
* `c` — テーブルを挙げる所
* `t` — そのテーブルの名前 -/
theorem item_underZone {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (hz : s.zone.isSome = true) {c : Msg} (hc : c ∈ tablesOf m) {t : String} (ht : tableNamed c = some t) : underZone t ∈ r.2.notes := by
  refine (item_environment h).2 ?_
  unfold Scope.underZones
  rw [ite_eq_left hz]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filterMap.2 ⟨c, hc, ht⟩))

/-- 題名: 読めた文（DEFAULT の無い DECLARE を除く）について、既定が UTC であるという前提も（`SET @@time_zone` の前なら）、`SET @@time_zone` の後でタイムゾーンによりうるという記録も残らなければ、`SET` が無いものとして見た文は、既定のタイムゾーンによりうるものを含まない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_unzoned {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (hb : it.kind.blank = false) (h1 : s.zone = none → zonePremise ∉ r.2.notes) (h2 : zoneAsked ∉ r.2.notes) : zonePremise ∉ ({ s with zone := none } : Scope).environment it.sql m := by
  intro hm
  cases hz : s.zone with
  | none => exact h1 hz ((item_environment h).1 hb (by rwa [show ({ s with zone := none } : Scope) = s from by rw [← hz]] at hm))
  | some z =>
    refine h2 ((item_environment h).2 ?_)
    have : s.asksZone it.sql m = true := by unfold Scope.asksZone; rw [hz]; simpa using hm
    unfold Scope.underZones
    rw [ite_eq_left (by rw [hz]; rfl), this, hb]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)

end Flowtract.GoogleSql.Tree
