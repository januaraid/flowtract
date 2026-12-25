import Flowtract.GoogleSql.Tree.Script.Translate
import Flowtract.GoogleSql.Tree.Script.Moved

/-!
# Flowtract.GoogleSql.Tree.Script.Gate — a statement that is run on some paths only

A script with IF is written as a list of statements, and a statement of a branch is run where a variable, the flag, is TRUE
(`Control.flat_ok`). `Dml.gated` gives a statement that changes rows this condition. The statement itself is given to the analyzer as it is
written; the condition is put into what was read.

* Every place where a query of the statement gets rows from — a scan of a table, a row made out of nothing — delivers them only where the flag is
  TRUE (`Flag.shut`). So where it is not, no expression of the source has a row to be computed on, and the source has no row.
* The source of an INSERT and of a MERGE delivers its rows only where the flag is TRUE, and carries the flag as a column (`Scan.under`).
* A clause `WHEN NOT MATCHED BY SOURCE` and a DELETE get the flag as a condition.
* An UPDATE becomes a MERGE whose source is one row, or none where the flag is not TRUE. A TRUNCATE becomes a DELETE.
* The expressions of the statement are written behind an IF as well: an engine may compute them on rows that a filter drops.

Where the flag is not TRUE, the table keeps its rows (`Dml.under_closed`, in `Script.GateRun`), and this outcome is permitted whatever the source
would do on a row (`Dml.gated_closed`, in `Script.GateShut`). Where it is TRUE, everything the statement permits stays permitted
(`Dml.gated_open`). **What can still fail where it is not TRUE**: an engine may compute an expression on a row before the filter below it drops the
row (`Core.Early`). BigQuery does not run the statement, so such a failure is one more permitted outcome, which a proof of normal execution has to
exclude. It cannot be excluded where the IF alone guards the source, as in `IF n > 0 THEN INSERT … SELECT DIV(k, n) …`. No counterexample is
confirmed that rests on such a failure alone (`Core.Closure.taken`, `Verify.Counterexample.Presents.taken`). Not to compute the source at all needs
an operator of its own in the trees and in the core.
-/

namespace Flowtract.GoogleSql.Tree

open Build

/-- 意味: 文を実行するかどうかを決める変数。`table` は、変数のテーブルの名前。`col` は、その列で、識別番号は使わない。 -/
structure Flag where
  table : String
  col : Col

/-- 意味: 変数の列に、識別番号 `b` を付けたもの。 -/
def Flag.at (f : Flag) (b : ColId) : Col := { f.col with id := b }

/-- 意味: 変数の値を読む式。変数のテーブルの、スカラーのサブクエリ。 -/
def Flag.read (f : Flag) (b : ColId) : Expr := .subquery boolT "SCALAR" [] none (.table ⟨[f.at b], false, []⟩ f.table "" [0])

/-- 意味: 変数が TRUE のときだけ、走査 `s` の行を渡す走査。行には、変数の値の列 `b` が付く。 -/
def Scan.under (s : Scan) (b : ColId) (f : Flag) : Scan :=
  .filter (hd (s.head.all ++ [f.at b])) (s.plus [(f.at b, f.read (b + 1))]) (at_ (f.at b))

/-- 意味: 変数が TRUE のときだけ、走査 `s` の行を、そのまま渡す走査。`b` は、変数を読むサブクエリの中の列に使う識別番号。 -/
def Flag.only (f : Flag) (b : ColId) (s : Scan) : Scan := .filter s.head s (f.read b)

/-- 意味: 入力に行が無くても行を作る走査であること。FROM の無い SELECT と、GROUP BY の無い集約。 -/
def Scan.alone : Scan → Bool
  | .singleRow _ | .aggregate _ _ [] _ => true
  | _ => false

/-- **Where a source gets its rows from.** Every scan of a table, and every scan that makes a row out of nothing, delivers its rows only where
the flag is TRUE. So nothing above it has a row to compute on where the flag is not TRUE.

意味: 問い合わせの中で行が生まれるすべての所で、変数が TRUE のときだけ行を渡すようにする、走査の置き換え方。 -/
def Flag.shut (f : Flag) (b : ColId) : Swap where
  scan h n a is := f.only b (.table h n a is)
  head _ _ _ _ := rfl
  over s := if s.alone then f.only b s else s
  over_head s := by split <;> rfl
  lone := some (f.only b (.singleRow (hd [])))

/-- 意味: `g` が TRUE のときだけ計算する式。そのほかでは NULL。列と定数は、エラーにならないので、そのまま。 -/
def Expr.under (g : Expr) (e : Expr) : Expr := match e with
  | .col .. | .lit .. => e
  | _ => ifE e.type g e (.lit e.type .null false 0)

/-- 意味: 変数が TRUE のときだけ当てはまる句。`g` は、ソースの行にある変数の列。ソースの行を持たない `NOT MATCHED BY SOURCE` の句では、変数を読む式 `r` を使う。 -/
def Clause.under (g r : Expr) (c : Clause) : Clause := match c.side with
  | .target => ⟨.target, ifE boolT r c.cond no, c.act.map (·.map (Expr.under r))⟩
  | s => ⟨s, Expr.under g c.cond, c.act.map (·.map (Expr.under g))⟩

/-- 意味: 変数 `f` が TRUE のときだけ、テーブルの行を変える MERGE。 -/
def mergeUnder (t : Target) (f : Flag) (s : Scan) (on : Expr) (cs : List Clause) : Dml :=
  let b := above ((Dml.merge s on cs).ids t)
  .merge (s.under b f) (Expr.under (at_ (f.at b)) on) (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1))))

/-- 意味: 1 行だけのソースとの MERGE として書いた UPDATE の句。 -/
def updateClause (t : Target) (sets : List (Option Expr)) : Clause := ⟨.both, yes, some ((t.cols.zip sets).map fun p => p.2.getD (at_ p.1))⟩

/-- **A statement that is run only where the flag is TRUE.**

意味: 変数 `f` が TRUE のときだけ、テーブルの行を変える文。

例: `IF 条件 THEN MERGE …; ELSE INSERT …; END IF` の MERGE では、条件の値を持つ変数。 -/
def Dml.under (t : Target) (f : Flag) (d : Dml) : Dml :=
  let b := above (d.ids t)
  match d with
  | .insert src => .insert (src.map fun s => (s.1.under b f, s.2.map (Expr.under (at_ (f.at b)))))
  | .update c sets => mergeUnder t f (.singleRow (hd [])) c [updateClause t sets]
  | .delete c => .delete (ifE boolT (f.read b) c no)
  | .truncate => .delete (f.read b)
  | .merge s on cs => mergeUnder t f s on cs

/-- **The condition of a statement**, put where its source gets its rows from and on the statement itself.

意味: 変数 `f` が TRUE のときだけ実行する文。文が読む走査のどれも、そのほかでは行を渡さず、文は、そのほかではテーブルの行を変えない。 -/
def Dml.gated (t : Target) (f : Flag) (d : Dml) : Dml := (d.rename (f.shut (above (d.ids t)))).under t f

end Flowtract.GoogleSql.Tree
