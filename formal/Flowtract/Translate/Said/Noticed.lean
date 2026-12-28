import Flowtract.Translate.Said.Shape

/-!
# Flowtract.Translate.Said.Noticed — readings that are altered on purpose do not pass the test

The written script is put together from what was read, so the test (`Reference.follow`) would say nothing if it compared what was read only with itself. It compares it with the places of the syntax tree: which variable a SET gives a value, which kind of statement
stands at a place, and which table it is about (`partKind`). The examples below are run by the build:

```sql
SET a = TRUE;
SET b = TRUE;
INSERT INTO kept (y) VALUES (TRUE);
```

The reading of this script passes. It does not when the two SETs are exchanged, when nothing is read for the INSERT, or when an INSERT into another table is read.

What is not compared here: the expressions and queries. They are those of the answer of the analyzer to the text of the same place, and that the answer says so is a premise (`TrustBoundary`, "Scripts").
-/

namespace Flowtract.Translate.Noticed

open Flowtract.GoogleSql.Tree
open Flowtract.GoogleSql.Tree.Reference (Seen FunTest followAll isDone)
open Flowtract.GoogleSql.Tree.Control (Flow Prog)

/-- 意味: 列 1 つ。 -/
def col (i : Nat) (n : String) (t : Ty) : Col := ⟨i, "", n, t⟩
/-- 意味: 変数 `n` に TRUE を入れる文を読んだもの。 -/
def puts (n : String) : Original := .set ⟨[n], [col 1 n boolTy], [.col (col 2 n boolTy) false], .project ⟨[col 2 n boolTy], false, []⟩ [(col 2 n boolTy, .lit boolTy (.bool true) false 0)] (.singleRow ⟨[], false, []⟩)⟩
/-- 意味: テーブル `n` への INSERT を読んだもの。 -/
def inserts (n : String) : Original :=
  .other (.dml ⟨n, [col 1 "y" boolTy], []⟩ (.insert [(.singleRow ⟨[], false, []⟩, [.lit boolTy (.bool true) false 0])]))
/-- 意味: 書かれたスクリプトの 3 つの場所。 -/
def setA : Part := { shape := .set "a" (0, 1), span := (0, 1), away := false }
@[inherit_doc setA] def setB : Part := { shape := .set "b" (2, 3), span := (2, 3), away := false }
@[inherit_doc setA] def insertAt : Part := { shape := .statement false, span := (4, 5), away := false, kind := .changes .insert "kept" }
/-- 意味: 書かれたスクリプト。 -/
def written : Prog Part := .stmt setA (.stmt setB (.stmt insertAt .done))
/-- 意味: 関数に、どの結果も許さない意味。検査は、意味を見ない。 -/
def silent : Meaning := { scalar := fun _ _ _ _ _ => False, form := fun _ _ _ _ => False, cast := fun _ _ _ _ _ => False, agg := fun _ _ _ _ => False, win := fun _ _ _ _ => False, pos := fun _ _ _ _ _ => False, tvf := fun _ _ _ _ _ => False, apart := fun _ => False }
/-- 意味: 場所 `a` のために、文 `w` を読んだこと。 -/
def got (a : Part) (w : Original) : GoogleSql.Tree.Reading Part := ⟨a, true, silent, typesOf [("@0:a", boolTy), ("@0:b", boolTy)], w, .lit boolTy .null false 0⟩
/-- 意味: 前に見えるもの。変数 `a` と `b`。 -/
def before : Seen := { vars := [("@0:a", boolTy, .keep), ("@0:b", boolTy, .keep)], funs := [] }
/-- 意味: 読んだもの `r` が、検査を通ること。書かれたスクリプトは、読んだものから組み立て直す。 -/
def passes (r : Flow (GoogleSql.Tree.Reading Part)) : Bool :=
  match candidate (varTableOf 0) (fun _ => none) (fun _ => none) written r with
  | .ok code => match followAll FunTest.called isScriptVar (partKind (fun _ _ => none) 0) 64 code [] before written.unroll r with
    | .ok (_, p, r, _) => isDone p && isDone r
    | .error _ => false
  | .error _ => false

/-- What the reader gives for the script passes. -/
example : passes (.stmt (got setA (puts "@0:a")) (.stmt (got setB (puts "@0:b")) (.stmt (got insertAt (inserts "kept")) .done))) = true := by decide +kernel
/-- The two SETs are exchanged. -/
example : passes (.stmt (got setA (puts "@0:b")) (.stmt (got setB (puts "@0:a")) (.stmt (got insertAt (inserts "kept")) .done))) = false := by decide +kernel
/-- The INSERT is lost. -/
example : passes (.stmt (got setA (puts "@0:a")) (.stmt (got setB (puts "@0:b")) .done)) = false := by decide +kernel
/-- The INSERT is read as one into another table. -/
example : passes (.stmt (got setA (puts "@0:a")) (.stmt (got setB (puts "@0:b")) (.stmt (got insertAt (inserts "other")) .done))) = false := by decide +kernel

end Flowtract.Translate.Noticed
