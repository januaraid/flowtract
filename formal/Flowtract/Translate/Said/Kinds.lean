import Flowtract.GoogleSql.Tree.Script.Said.Told
import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.Translate.Said.Kinds — what the places of a script are for `Told`

A place names its variables as they are written, and what was read for it names their tables; `varTableOf` leads from one to the other.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part)
open Flowtract.GoogleSql.Tree.Reference (PlaceKind)

/-- 意味: ジョブ `j` の変数 `n` のテーブルの名前（`Scope.varTable`）。例: 0 番のジョブの `Cutoff` では `@0:cutoff`。 -/
def varTableOf (j : Nat) (n : String) : String := "@" ++ toString j ++ ":" ++ GoogleSql.Tree.variableKey n

/-- 意味: ジョブ `j` のスクリプトの場所の、`Told` での役目。変数は、そのテーブルの名前で言う（`varTableOf`）。名前も、文の種類と対象も、書かれた型も、構文木だけから取る。`SET @@time_zone`、EXECUTE IMMEDIATE、CALL、CREATE PROCEDURE、CREATE TABLE FUNCTION は、証明が扱わない `other` である。 -/
def partKind (j : Nat) (a : Part) : PlaceKind := match a.shape with
  | .statement _ | .routine _ | .change => .plain a.kind
  | .set name _ => .sets (varTableOf j name)
  | .fields names _ => .fields (names.map (varTableOf j))
  | .declare names _ _ => match a.kind with
    | .declares type => .declares (names.map (varTableOf j)) type
    | _ => .other
  | .test .. => .test
  | .subject v => .subject (varTableOf j (GoogleSql.Tree.caseName v.1))
  | .turn _ => .turn
  | .row name .. => .row (varTableOf j name)
  | .unturned name _ => .unturned (varTableOf j name)
  | .leave | .close _ | .region => .silent
  | .transaction true _ => .begins
  | .transaction false none => .commits
  | .transaction false (some _) => .undoes
  | .defined _ | .tableFunction .. | .other _ | .execute _ | .call _ | .back _ | .outside .. | .zone _ => .other

end Flowtract.Translate
