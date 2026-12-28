import Flowtract.GoogleSql.Tree.Script.Syntax
import Flowtract.GoogleSql.Tree.Doc

/-!
# Flowtract.GoogleSql.Tree.Script.Sem — what a script does to the tables

The meaning of the statements that are no queries, on the rows of the tables. Expressions and scans have the meaning of a query
(`Expr.Ev`, `Scan.Ev`, `Stmt.Ev`). Everything is a relation "this outcome is permitted"; an outcome is the new rows of the table
(in any order: a table has none) or an error.

**What the reference says** (GoogleSQL for BigQuery: data manipulation language, procedural language, debugging statements).
* INSERT adds the rows; a column left out gets its default value or NULL.
* DELETE and UPDATE work on the rows for which the condition is TRUE. Every expression is computed on the rows as they were
  before the statement.
* `UPDATE … FROM`: a row that joins with no row is not updated; one that joins with several is a run-time error.
* MERGE joins the table and the source; for every row of the result only the first clause that applies is carried out. If a
  row of the table matches several source rows and the statement tries to update or delete it, that is a run-time error.
* ASSERT fails if the condition is FALSE or NULL. An array with a NULL element cannot be written, a NULL array is written as an
  empty one. A NULL in a REQUIRED column and a text longer than STRING(L) or BYTES(L) are errors.
* A statement that fails changes nothing, and the script ends. What the statements before it did stays: there is no transaction.

**What was chosen where the reference is not explicit.** Every choice permits an error that the engine may not have, and never
leaves out a result without saying that an error is possible; so a proof that nothing fails covers both readings.
* "Several source rows": the reference names the error for a statement with a clause that updates, when several source rows match a
  row the statement tries to update or delete. It is certain here where the row is updated and a clause applies to a second pair of it
  (`Clash`). Where a clause applies to one of the pairs only, or every clause that applies deletes, the text can be read both ways:
  the error (`Twice`) and the outcome without it are permitted.
* A subquery or an external call in a condition or in a new value may fail on a row that does not need it, as inside IF and
  CASE of a query (`Expr.Ev.early`): the engine gives no promise.
* A new value, or the condition of a clause, may be evaluated on a row that does not need it, as in the SELECT list of a query with WHERE.
  These errors are not among the outcomes below: the reader puts a query beside the statement that permits them (`Target.beside`).
* More rows in the table of a MERGE than INT64 can count are an error: a limit of the environment, as for ROW_NUMBER.
* A variable is a table with one row. That a table holds an empty array for a NULL one does not hold for a variable: the reader puts
  an array into a STRUCT with one field (`heldIn`). The reference does not say what a variable holds that is given a NULL array: it may stay NULL or
  be an empty array, and which of them is settled when the value is given (`Rests`).
* An array with a NULL element is an error in a variable as in a table. The reference states this for tables, and BigQuery can keep such
  an array inside a query; so a script may succeed where only the error is permitted here. Nothing is established wrongly by this, because
  a proof has to exclude the error; a counterexample that rests on it need not happen in BigQuery.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each)

variable (M : Meaning) (x : Ctx)

/-! ## One statement that changes rows -/

/-- 意味: 値が、列の制限に合うこと。長さは、STRING では文字の数、BYTES ではバイトの数。 -/
def Limit.fits (l : Limit) (v : Value) : Bool :=
  !(l.required && v.isNone) && match l.length, v with
    | some n, some (.str s) => s.length ≤ n
    | some n, some (.bytes b) => b.length ≤ n
    | some _, some _ => false
    | _, _ => true

/-- 意味: 行のどの値も、列の制限に合うこと。制限が書かれていない列には、制限が無い。 -/
def fitsAll : List Limit → List Value → Bool
  | l :: ls, v :: vs => l.fits v && fitsAll ls vs
  | _, _ => true

/-- 意味: INSERT が加える行。どのソースの走査も、どの行の式も計算する。 -/
inductive Added.Ev : List (Scan × List Expr) → Except Err (List (List Value)) → Prop
  | nil : Added.Ev [] (.ok [])
  | cons {s es rest l new more} : Scan.Ev M x .empty s (.ok l) → Each (fun r v => Exprs.Ev M x .empty r es (.ok v)) l new →
      Added.Ev rest (.ok more) → Added.Ev ((s, es) :: rest) (.ok (new ++ more))
  | scanErr {src s es e} : (s, es) ∈ src → Scan.Ev M x .empty s (.error e) → Added.Ev src (.error e)
  | err {src s es l r e} : (s, es) ∈ src → Scan.Ev M x .empty s (.ok l) → r ∈ l → Exprs.Ev M x .empty r es (.error e) →
      Added.Ev src (.error e)

/-- 意味: UPDATE の後の、列 1 つの値。`v` は条件の値。条件が TRUE で、列に新しい値の式があれば、その値。そうでなければ、元の値。 -/
def NewValue (r : Asn) (v : Value) (c : Col × Option Expr) (w : Value) : Prop := match c.2 with
  | some e => if v = some (.bool true) then Expr.Ev M x .empty r e (.ok w) else r c.1.id = some w
  | none => r c.1.id = some w

/-- 意味: ソースの行。走査が渡す列だけを持つ。 -/
def Source (s : Scan) (ss : List Asn) : Prop := ∃ l, Scan.Ev M x .empty s (.ok l) ∧ ss = l.map (Asn.only s.head.ids)

/-- **One row of the join of a MERGE**, with the label of the row of the table it comes from.

意味: MERGE の結合の結果の 1 行。`target` は、もとになったテーブルの行の番号（無ければ「なし」）。`row` は、両方の列を持つ行で、
相手が無い側の列は NULL。 -/
structure Joined (ι : Type) where
  target : Option ι
  side : Side
  row : Asn

/-- **The rows of the join.** `ts`: the rows of the table, each with a label of its own. `hits`: for every row of the table, which
source rows match.

意味: MERGE の結合の結果。テーブルの行（番号付き）ごとに、対応するソースの行との組。対応する行が無ければ、その行だけ。その後に、
どの行にも対応しないソースの行。 -/
def joined {ι : Type} (t s : Head) (ts : List (Asn × ι)) (ss : List Asn) (hits : List (List Bool)) : List (Joined ι) :=
  ((ts.zip hits).flatMap fun a =>
    if a.2.any id then ((ss.zip a.2).filter (·.2)).map fun b => ⟨some a.1.2, .both, a.1.1.with b.1⟩
    else [⟨some a.1.2, .target, a.1.1.with (nullRow s)⟩]) ++
  (ss.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => ⟨none, .source, (nullRow t).with b.1⟩

/-- 意味: 句の並びに、1 から番号を付けたもの。 -/
def numbered (cs : List Clause) : List (Nat × Clause) := cs.zipIdx.map fun c => (c.2 + 1, c.1)

/-- 意味: 句のうち、`side` の行のためのもの。番号はそのまま。 -/
def clausesFor (side : Side) (cs : List Clause) : List (Nat × Clause) := (numbered cs).filter (·.2.side = side)

/-- 意味: 行 `r` で、条件が TRUE になる最初の句の番号。無ければ 0。後の句の条件は計算しない。 -/
inductive Chosen.Ev (r : Asn) : List (Nat × Clause) → Except Err Nat → Prop
  | nil : Chosen.Ev r [] (.ok 0)
  | hit {n c cs} : Expr.Ev M x .empty r c.cond (.ok (some (.bool true))) → Chosen.Ev r ((n, c) :: cs) (.ok n)
  | miss {n c cs v res} : Expr.Ev M x .empty r c.cond (.ok v) → v ≠ some (.bool true) → Chosen.Ev r cs res →
      Chosen.Ev r ((n, c) :: cs) res
  | err {n c cs e} : Expr.Ev M x .empty r c.cond (.error e) → Chosen.Ev r ((n, c) :: cs) (.error e)
  /-- A condition that is no BOOL: not possible in SQL the analyzer accepts, but said here as in `Expr.Ev`. -/
  | bad {n c cs v} : Expr.Ev M x .empty r c.cond (.ok v) → v.isBoolish = false → Chosen.Ev r ((n, c) :: cs) (.error .typeMismatch)

/-- 意味: 句 `n` が書く行の式。書かない句（DELETE）と、番号 0 では「なし」。 -/
def written (cs : List Clause) (n : Nat) : Option (List Expr) := ((numbered cs).lookup n).bind (·.act)

/-- 意味: 結合の結果の 1 行から、書かれる行。書く句が当てはまらなければ「なし」。 -/
def Wrote (cs : List Clause) (r : Asn) (n : Nat) (v : Option (List Value)) : Prop := match written cs n with
  | some es => ∃ vs, v = some vs ∧ Exprs.Ev M x .empty r es (.ok vs)
  | none => v = none

/-- 意味: 更新か削除を受けるテーブルの行が、複数のソースの行に対応すること。`js` は結合の結果、`ns` はその行ごとの句の番号。 -/
def Twice {ι : Type} [DecidableEq ι] (js : List (Joined ι)) (ns : List Nat) : Prop :=
  ∃ i, (∃ p ∈ js.zip ns, p.1.target = some i ∧ p.2 ≠ 0) ∧ 2 ≤ (js.filter (·.target = some i)).length

/-- **The error of several source rows that is certain.** `Twice` says where it is possible.

意味: 更新されるテーブルの行に、句が当てはまる組が 2 つ以上あること。このときは必ずエラーになる。組が複数あっても、句が当てはまる組が
1 つだけのときと、当てはまる句がどれも削除のときは、公式の文章からは決まらないので、エラーも、エラーでない結果も許す。 -/
def Clash {ι : Type} [DecidableEq ι] (cs : List Clause) (js : List (Joined ι)) (ns : List Nat) : Prop :=
  ∃ i, (∃ p ∈ js.zip ns, p.1.target = some i ∧ (written cs p.2).isSome = true) ∧
    2 ≤ ((js.zip ns).filter fun p => decide (p.1.target = some i) && decide (p.2 ≠ 0)).length

/-- 意味: どの句も当てはまらなかったテーブルの行。 -/
def untouched {ι : Type} [DecidableEq ι] (ts : List (Asn × ι)) (js : List (Joined ι)) (ns : List Nat) : List Asn :=
  (ts.filter fun t => (js.zip ns).all fun p => decide (p.1.target = some t.2 → p.2 = 0)).map (·.1)

/-- 意味: 句の条件と、書く値の式のすべて。 -/
def Clause.values (c : Clause) : List Expr := c.act.getD []

/-- **What a statement may make of the rows of its table.**

意味: 文の後のテーブルの行として許されるもの（順序は問わない）か、エラー。 -/
inductive Dml.Ev (t : Target) : Dml → Except Err (List (List Value)) → Prop
  | insert {src ts old new rows} : Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r v => r.vals t.ids = some v) ts old →
      Added.Ev M x src (.ok new) → (∀ r ∈ new, fitsAll t.limits r = true) → rows.Perm (old ++ new) → Dml.Ev t (.insert src) (.ok rows)
  | insertErr {src e} : Added.Ev M x src (.error e) → Dml.Ev t (.insert src) (.error e)
  | insertUnfit {src new r} : Added.Ev M x src (.ok new) → r ∈ new → fitsAll t.limits r = false →
      Dml.Ev t (.insert src) (.error .argument)
  /-- `vs`: the values of the condition. Only a changed row has to fit the columns. -/
  | update {c sets ts vs new rows} : Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs →
      Each (fun p r => Each (NewValue M x p.1 p.2) (t.cols.zip sets) r) (ts.zip vs) new →
      (∀ p ∈ vs.zip new, p.1 = some (.bool true) → fitsAll t.limits p.2 = true) → rows.Perm new → Dml.Ev t (.update c sets) (.ok rows)
  | updateCond {c sets ts r e} : Scan.Ev M x .empty t.scan (.ok ts) → r ∈ ts → Expr.Ev M x .empty r c (.error e) →
      Dml.Ev t (.update c sets) (.error e)
  | updateErr {c sets ts vs r a e} : Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs →
      (r, some (.bool true)) ∈ ts.zip vs → some a ∈ (t.cols.zip sets).map (·.2) → Expr.Ev M x .empty r a (.error e) →
      Dml.Ev t (.update c sets) (.error e)
  /-- A subquery or an external call of a new value fails on a row that is not changed. -/
  | updateEarly {c sets ts vs r a p e} : Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs →
      r ∈ ts → some a ∈ (t.cols.zip sets).map (·.2) → Apart M a p → Expr.Ev M x .empty r p (.error e) → Dml.Ev t (.update c sets) (.error e)
  /-- A condition that is no BOOL: as for `Chosen.Ev.bad`. -/
  | updateBad {c sets ts vs v} : Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs →
      v ∈ vs → v.isBoolish = false → Dml.Ev t (.update c sets) (.error .typeMismatch)
  | updateUnfit {c sets ts vs new r} : Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs →
      Each (fun p r => Each (NewValue M x p.1 p.2) (t.cols.zip sets) r) (ts.zip vs) new → (some (.bool true), r) ∈ vs.zip new →
      fitsAll t.limits r = false → Dml.Ev t (.update c sets) (.error .argument)
  | delete {c ts vs kept rows} : Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs →
      Each (fun r v => r.vals t.ids = some v) (((ts.zip vs).filter (·.2 ≠ some (.bool true))).map (·.1)) kept → rows.Perm kept →
      Dml.Ev t (.delete c) (.ok rows)
  | deleteCond {c ts r e} : Scan.Ev M x .empty t.scan (.ok ts) → r ∈ ts → Expr.Ev M x .empty r c (.error e) → Dml.Ev t (.delete c) (.error e)
  | deleteBad {c ts vs v} : Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs →
      v ∈ vs → v.isBoolish = false → Dml.Ev t (.delete c) (.error .typeMismatch)
  | truncate : Dml.Ev t .truncate (.ok [])
  /-- `hits`: which source rows match; `ns`: which clause applies to every row of the join; `ws`: the rows the clauses write. -/
  | merge {s on cs ts ss hits js ns ws old rows} : Scan.Ev M x .empty t.scan (.ok ts) → Core.InInt64 ts.length → Source M x s ss →
      Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits →
      js = joined t.scan.head s.head ts.zipIdx ss hits →
      Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns →
      Each (fun p v => Wrote M x cs p.1.row p.2 v) (js.zip ns) ws → ¬ Clash cs js ns → (∀ r ∈ ws.filterMap id, fitsAll t.limits r = true) →
      Each (fun r v => r.vals t.ids = some v) (untouched ts.zipIdx js ns) old → rows.Perm (old ++ ws.filterMap id) → Dml.Ev t (.merge s on cs) (.ok rows)
  | mergeMany {s on cs ts} : Scan.Ev M x .empty t.scan (.ok ts) → ¬ Core.InInt64 ts.length → Dml.Ev t (.merge s on cs) (.error (.size .rowNumber))
  | mergeSource {s on cs ts e} : Scan.Ev M x .empty t.scan (.ok ts) → Scan.Ev M x .empty s (.error e) → Dml.Ev t (.merge s on cs) (.error e)
  | mergeOn {s on cs ts ss r e} : Scan.Ev M x .empty t.scan (.ok ts) → Source M x s ss → r ∈ ts →
      OnEach.Ev M x .empty (some on) r ss (.error e) → Dml.Ev t (.merge s on cs) (.error e)
  | mergeCond {s on cs ts ss hits j e} : Scan.Ev M x .empty t.scan (.ok ts) → Source M x s ss →
      Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits → j ∈ joined t.scan.head s.head ts.zipIdx ss hits →
      Chosen.Ev M x j.row (clausesFor j.side cs) (.error e) → Dml.Ev t (.merge s on cs) (.error e)
  /-- A subquery or an external call of a condition fails on a row of the join that does not need it. -/
  | mergeCondEarly {s on cs ts ss hits j c p e} : Scan.Ev M x .empty t.scan (.ok ts) → Source M x s ss →
      Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits → j ∈ joined t.scan.head s.head ts.zipIdx ss hits →
      c ∈ cs → Apart M c.cond p → Expr.Ev M x .empty j.row p (.error e) → Dml.Ev t (.merge s on cs) (.error e)
  | mergeErr {s on cs ts ss hits js ns j n es e} : Scan.Ev M x .empty t.scan (.ok ts) → Source M x s ss →
      Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits →
      js = joined t.scan.head s.head ts.zipIdx ss hits →
      Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns → (j, n) ∈ js.zip ns → written cs n = some es →
      Exprs.Ev M x .empty j.row es (.error e) → Dml.Ev t (.merge s on cs) (.error e)
  /-- The same for the new values. -/
  | mergeEarly {s on cs ts ss hits js ns j c a p e} : Scan.Ev M x .empty t.scan (.ok ts) → Source M x s ss →
      Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits →
      js = joined t.scan.head s.head ts.zipIdx ss hits →
      Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns → j ∈ js → c ∈ cs → a ∈ c.values → Apart M a p →
      Expr.Ev M x .empty j.row p (.error e) → Dml.Ev t (.merge s on cs) (.error e)
  /-- A row the statement changes matches several source rows, or a written row does not fit the columns. The first does not exclude
  the outcome of `merge`; only `Clash` does. -/
  | mergeUnfit {s on cs ts ss hits js ns ws e} : Scan.Ev M x .empty t.scan (.ok ts) → Source M x s ss →
      Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits →
      js = joined t.scan.head s.head ts.zipIdx ss hits →
      Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns →
      Each (fun p v => Wrote M x cs p.1.row p.2 v) (js.zip ns) ws →
      (Twice js ns ∧ e = .manyRows) ∨ ((∃ r ∈ ws.filterMap id, fitsAll t.limits r = false) ∧ e = .argument) → Dml.Ev t (.merge s on cs) (.error e)
  /-- The table itself cannot be read. -/
  | scanErr {d e} : d ≠ .truncate → Scan.Ev M x .empty t.scan (.error e) → Dml.Ev t d (.error e)

/-! ## Results that are written -/

/-- 意味: 行の並びを、列の型が `ts` のテーブルに書き込んだもの。書き込めない行があれば「なし」。 -/
def writeAll (ts : List SqlType) (rows : List (List Value)) : Option (List (List Value)) := rows.mapM (Core.Row.write · ts)

/-- 意味: 列の型が `ts` のテーブルに、行の並びを書き込んだ結果。 -/
def stored (ts : List SqlType) (rows : List (List Value)) : Except Err (List (List Value)) := match writeAll ts rows with
  | some rows => .ok rows
  | none => .error .nullElement

/-- 意味: 許される結果が `E` の処理の結果を、列の型が `ts` のテーブルに書き込んだとき、許される結果。 -/
def Put (ts : List SqlType) (E : Except Err (List (List Value)) → Prop) (r : Except Err (List (List Value))) : Prop := ∃ res, E res ∧ r = res >>= stored ts

/-- 意味: テーブルの列の型。 -/
def Target.types (t : Target) : List SqlType := t.cols.filterMap (·.type.sql?)

/-- 意味: 文の結果を書き込んだもの。 -/
def Dml.Put (t : Target) (d : Dml) : Except Err (List (List Value)) → Prop := Tree.Put t.types (Dml.Ev M x t d)

/-! ## A script

The state is what the script has written so far. Everything else is read from the tables as they were before. -/

/-- 意味: スクリプトがここまでに書いたものの、新しい順の並び。`none` は、消したテーブル。 -/
abbrev State := List (String × Option (List (List Value)))

/-- 意味: スクリプトの途中で、名前を読んだときの内容。書いていない名前は、スクリプトの前の内容 `T` を読む。 -/
def State.tables (T : Tables) (st : State) : Tables := fun n r => match st.lookup n with
  | some (some rows) => r = .ok (rows.map store)
  | some none => r = .error .argument
  | none => T n r

/-- 意味: テーブルがあるかどうか。スクリプトが作っても消してもいない名前では、`E`（分からなければ「なし」）。スクリプトの間だけの
テーブルは、`E` が何も言わなければ、スクリプトの前には無い。 -/
def State.has (E : String → Option Bool) (st : State) (n : String) (temp : Bool) : Option Bool := match st.lookup n with
  | some c => some c.isSome
  | none => (E n).or (if temp then some false else none)

/-- 意味: テーブルのすべての列を、そのまま読む問い合わせ。 -/
def Target.all (t : Target) : Stmt := ⟨t.cols.map fun c => (c.name, c), t.scan, false⟩

/-- 意味: テーブルの並びの、どれも変えない内容か、エラー。行を読んで、そのまま書き込む。 -/
inductive Unmoved (T : Tables) : List Target → Except Err (List (List (List Value))) → Prop
  | nil : Unmoved T [] (.ok [])
  | cons {t ts rows rs} : Put t.types (Stmt.Ev M T t.all) (.ok rows) → Unmoved T ts (.ok rs) → Unmoved T (t :: ts) (.ok (rows :: rs))
  | err {t ts e} : Put t.types (Stmt.Ev M T t.all) (.error e) → Unmoved T (t :: ts) (.error e)
  | later {t ts rows e} : Put t.types (Stmt.Ev M T t.all) (.ok rows) → Unmoved T ts (.error e) → Unmoved T (t :: ts) (.error e)

/-- **What a statement writes**: the contents of `Command.writes`, in this order.

A statement of a branch that is not taken computes nothing. The table it would change, and the variables it would set, keep their rows: they are read and written as they
are, which says of their order as little as every other statement does.

意味: 文が書く内容か、エラー。`T` は、文が読むテーブルの内容。変数を設定する文と ASSERT の問い合わせは、1 行を返す。条件の付いた文は、条件の変数が TRUE の
ときだけ行う。FALSE か NULL なら、文のどの部分も計算せず、行を変える文の対象と、値を入れる変数は、いまの内容のままである。条件が読めなければ、エラー。 -/
inductive Command.Ev (T : Tables) : Command → Except Err (List (List (List Value))) → Prop
  | dml {t d rows} : Dml.Put M (.mk T []) t d (.ok rows) → Command.Ev T (.dml t d) (.ok [rows])
  | dmlErr {t d e} : Dml.Put M (.mk T []) t d (.error e) → Command.Ev T (.dml t d) (.error e)
  | create {n m p q rows} : Put q.types (Stmt.Ev M T q) (.ok rows) → Command.Ev T (.create n m p q) (.ok [rows])
  | createErr {n m p q e} : Put q.types (Stmt.Ev M T q) (.error e) → Command.Ev T (.create n m p q) (.error e)
  | empty {n m p cs} : Command.Ev T (.empty n m p cs) (.ok [[]])
  | set {ns q vs} : Put q.types (Stmt.Ev M T q) (.ok [vs]) → Command.Ev T (.set ns q) (.ok (vs.map fun v => [[v]]))
  | setErr {ns q e} : Put q.types (Stmt.Ev M T q) (.error e) → Command.Ev T (.set ns q) (.error e)
  | assert {q} : Stmt.Ev M T q (.ok [[some (.bool true)]]) → Command.Ev T (.assert q) (.ok [])
  /-- FALSE and NULL. -/
  | assertFails {q v} : Stmt.Ev M T q (.ok [[v]]) → v ≠ some (.bool true) → Command.Ev T (.assert q) (.error .argument)
  | assertErr {q e} : Stmt.Ev M T q (.error e) → Command.Ev T (.assert q) (.error e)
  | query {b q rows} : Put q.types (Stmt.Ev M T q) (.ok rows) → Command.Ev T (.query b q) (.ok [])
  | queryErr {b q e} : Put q.types (Stmt.Ev M T q) (.error e) → Command.Ev T (.query b q) (.error e)
  | taken {f c l res} : T f (.ok l) → Opened l → Command.Ev T c res → Command.Ev T (.gated f c) res
  | shut {f c l ts res} : T f (.ok l) → ¬ Opened l → c.kept = some ts → Unmoved M T ts res → Command.Ev T (.gated f c) res
  | flagErr {f c e} : T f (.error e) → Command.Ev T (.gated f c) (.error e)

/-- 意味: CREATE TABLE がテーブルを作りうること。OR REPLACE か、テーブルが無いとき。そのほかの、内容を書く文は、いつも行う。 -/
def Command.runs (E : String → Option Bool) (st : State) : Command → Prop
  | .create n m p _ | .empty n m p _ => m = .replace ∨ st.has E n p ≠ some true
  | .drop .. => False
  | .dml .. | .set .. | .assert _ | .query .. | .gated .. => True

/-- 意味: CREATE TABLE が書かれている名前と働き。 -/
def Command.creates : Command → Option (String × CreateMode × Bool)
  | .create n m p _ | .empty n m p _ => some (n, m, p)
  | .dml .. | .drop .. | .set .. | .assert _ | .query .. | .gated .. => none

/-- **One statement**: the state after it, or an error. Where it is not known whether a table exists (`State.has`), both outcomes are
permitted.

意味: 文 1 つの後の状態か、エラー。`T` は、スクリプトの前のテーブルの内容。 -/
inductive Step.Ev (E : String → Option Bool) (T : Tables) (st : State) : Command → Except Err State → Prop
  | run {c rs} : c.runs E st → Command.Ev M (st.tables T) c (.ok rs) → Step.Ev E T st c (.ok (c.writes.zip (rs.map some) ++ st))
  | fail {c e} : c.runs E st → Command.Ev M (st.tables T) c (.error e) → Step.Ev E T st c (.error e)
  | there {c n p} : c.creates = some (n, .new, p) → st.has E n p ≠ some false → Step.Ev E T st c (.error .argument)
  | keep {c n p} : c.creates = some (n, .keep, p) → st.has E n p ≠ some false → Step.Ev E T st c (.ok st)
  | drop {n quiet} : quiet = true ∨ st.has E n false ≠ some false → Step.Ev E T st (.drop n quiet) (.ok ((n, none) :: st))
  | dropErr {n} : st.has E n false ≠ some true → Step.Ev E T st (.drop n false) (.error .argument)

/-- **A script.** The outcome is the state after it, and the error that ended it, if there was one.

意味: スクリプトの結果として許されるもの。後の状態と、エラーで終わったときはそのエラー。エラーになった文は何も変えず、その前の文が
したことは残る。文ごとに、使う関数の意味を持つ（`S` は、その意味で読んだ、スクリプトの前のテーブルの内容）。 -/
inductive Script.Ev (E : String → Option Bool) (S : Meaning → Tables) : State → List (Meaning × Command) → State × Option Err → Prop
  | done {st} : Script.Ev E S st [] (st, none)
  | next {st M c st' cs res} : Step.Ev M E (S M) st c (.ok st') → Script.Ev E S st' cs res → Script.Ev E S st ((M, c) :: cs) res
  | stop {st M c cs e} : Step.Ev M E (S M) st c (.error e) → Script.Ev E S st ((M, c) :: cs) (st, some e)

end Flowtract.GoogleSql.Tree
