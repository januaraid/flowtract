import Flowtract.GoogleSql.Core.Merge.Rules
import Flowtract.GoogleSql.Core.Inputs
import Flowtract.GoogleSql.Core.Several

/-!
# Flowtract.GoogleSql.Core.Merge.Plan — the three queries a MERGE is turned into, as one shape

The conversion turns `MERGE` into three nodes: the rows of the table with their numbers, the pairs of rows with the clause that
applies and its new values, and the table afterwards. They differ from one MERGE to the next only in a few parameters (`Merge.Shape`).
The plans below are those with the conditions in place (`Rel.push`), so for a generated model the three equations are `rfl`.

`Shape.rules` reads off the shape what the MERGE does with the rows (`Merge.Rules`).
-/

namespace Flowtract.GoogleSql.Core.Merge

def cols (k : Nat) : List Expr := (List.range k).map .col
def yes : Expr := .lit .bool (some (.bool true))
def no : Expr := .lit .bool (some (.bool false))
def num (k : Int) : Expr := .lit .int64 (some (.int k))

/-- 意味: MERGE から翻訳が作る 3 つの問い合わせの、文ごとに変わる部分。

* `n` — テーブルの列の数。
* `m` — ソースの列の数。
* `on` — ON の条件。
* `act` — 当てはまる句の番号の式。
* `vals` — 句が書く値の式。
* `ws` — 行を書く句の番号。
* `vars` — スクリプトの変数を 1 行 1 列に持つテーブルの名前。

式が読む列の位置は、0 から `n - 1` がテーブル、`n` が行番号、`n + 1` が「テーブルに在る」、`n + 2` から `m` 個がソース、`n + m + 2` が
「ソースに在る」である。`act` は、その次から変数を読める。`vals` が `n + m + 3` で読むのは、句の番号である。 -/
structure Shape where
  n : Nat
  m : Nat
  on : Expr
  act : Expr
  vals : List Expr
  ws : List Int
  vars : List String := []

/-- 意味: 列 1 にある句の番号が、行を書く句の番号であること。 -/
def writesE (ws : List Int) : Expr := ws.foldr (fun k e => .ite (.call .eq [.col 1, num k]) yes e) no
/-- 意味: 組が、外側の行の列 `i` にある番号のもので、句が当てはまること。 -/
def touchE (i : Nat) : Expr := .conn false [.ite (.call .eq [.col 0, .outer i]) (.ite (.call .eq [.col 1, num 0]) no yes) no]
/-- 意味: 外側の組に句が当てはまり、この組が、外側の組と同じ行番号を持つこと。 -/
def partnerE : Expr := .conn false [.ite (.call .eq [.outer 1, num 0]) no (.ite (.call .eq [.col 0, .outer 0]) yes no)]

/-- 意味: 行番号を付けたテーブル。 -/
def oldPlan (T : String) : Rel := .window [] [] .rowNumber [] (.scan T)

/-- 意味: 変数の値を、列として足す。 -/
def varsOver : List String → Nat → Rel → Rel
  | [], _, q => q
  | v :: vs, k, q => varsOver vs (k + 1) (.apply .scalar k (.scan v) q)

/-- 意味: 組ごとの、行番号、当てはまる句の番号、句の書く値。 -/
def Shape.actsPlan (x : Shape) (O : String) (SRC : Rel) : Rel :=
  .project (.col x.n :: .col (x.n + x.m + 3) :: x.vals)
    (.project (cols (x.n + x.m + 3) ++ [x.act])
      (varsOver x.vars (x.n + x.m + 3) (.join .full (x.n + 2) (x.m + 1) x.on
        (.project (cols (x.n + 1) ++ [yes]) (.scan O))
        (.project (cols x.m ++ [yes]) SRC))))

def touching (i : Nat) (A : String) : Rel := .project [.col 0] (.filter (touchE i) (.project [.col 0, .col 1] (.scan A)))
def partners (A : String) : Rel := .filter partnerE (.project [.col 0] (.scan A))

/-- 意味: 句の当てはまらない、元の行。 -/
def Shape.keptPlan (x : Shape) (O A : String) : Rel :=
  .project (cols x.n) (.filter (.conn false [.ite (.col (x.n + 1)) no yes])
    (.project (cols (x.n + 2)) (.apply .exists (x.n + 1) (touching x.n A) (.scan O))))

/-- 意味: 句の書く行。2 つのスカラーサブクエリは、テーブルの 1 行に相手が 2 行以上あるときに MERGE を失敗させるためのもの。 -/
def Shape.writtenPlan (x : Shape) (A : String) : Rel :=
  .project ((List.range x.n).map fun i => .col (i + 2)) (.filter (.conn false [writesE x.ws])
    (.project (cols (x.n + 3) ++ [.ite (writesE x.ws) (.col (x.n + 3)) (num 0)])
      (.apply .scalar (x.n + 3) (touching 0 A)
        (.project (cols (x.n + 2) ++ [.ite no (.col (x.n + 2)) (num 0)])
          (.apply .scalar (x.n + 2) (partners A) (.scan A))))))

/-- 意味: MERGE の後のテーブル。 -/
def Shape.afterPlan (x : Shape) (O A : String) : Rel := .union (x.keptPlan O A) (x.writtenPlan A)

/-- 意味: 値があれば、INT64 の定数であることが、式の形だけから分かること。 -/
def picksInt : Expr → Bool
  | .lit _ (some (.int _)) => true
  | .ite _ a b => picksInt a && picksInt b
  | _ => false

/-- 意味: 翻訳の作る形であれば満たす条件。作成者の書いた式が行番号を読まず、句の番号が定数で、0 は行を書く句の番号でなく、値の式が列と同じ数だけある。 -/
def Shape.formed (x : Shape) : Bool :=
  picksInt x.act && !x.ws.contains 0 && (x.vals.length == x.n) &&
  x.on.colsAll (· != x.n) && x.act.colsAll (· != x.n) && Expr.colsAllList (· != x.n) x.vals

/-- 意味: 式がどれも、どの行でも失敗しないことが、式の形だけから分かること。 -/
def Shape.calm (x : Shape) : Bool := x.on.static && x.act.static && x.vals.all (·.static)

/-- 意味: 値が整数であるときの、その整数。整数でなければ 0。 -/
def intOf : Value → Int
  | some (.int i) => i
  | _ => 0

def tt : Value := some (.bool true)
/-- 意味: 対応する組の行。行番号の列は NULL にする。どの式も読まない列である（`Shape.formed`）。 -/
def pair (a b : Row) (i : Value := none) : Row := (a ++ [i, tt]) ++ (b ++ [tt])
/-- 意味: 相手の無い、テーブルの行。 -/
def half (m : Nat) (a : Row) (i : Value := none) : Row := (a ++ [i, tt]) ++ nulls (m + 1)
/-- 意味: 相手の無い、ソースの行。 -/
def lone (n : Nat) (b : Row) : Row := nulls (n + 2) ++ (b ++ [tt])

/-- 意味: 組の行 `r` に当てはまる句の番号と、句の書く行。`vs` は変数の値。 -/
def Shape.cell (x : Shape) (env : Env) (vs r : Row) : Int × Row :=
  let v := (x.act.eval env [] (r ++ vs).full).val
  (intOf v, rowOf (exprsOf env [] x.vals) (r ++ [v]))

/-- 意味: 形から読み取った、MERGE の規則。 -/
def Shape.rules (x : Shape) (env : Env) (vs : Row := []) : Rules where
  on a b := (x.on.eval env [] (pair a b).full).val.isTrue
  both a b := x.cell env vs (pair a b)
  target a := x.cell env vs (half x.m a)
  source b := x.cell env vs (lone x.n b)
  writes k := x.ws.contains k

end Flowtract.GoogleSql.Core.Merge
