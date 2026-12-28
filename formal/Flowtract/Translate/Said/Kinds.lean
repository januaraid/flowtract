import Flowtract.GoogleSql.Tree.Script.Said.Told
import Flowtract.GoogleSql.Tree.Script.Items
import Flowtract.Translate.Scripts

/-!
# Flowtract.Translate.Said.Kinds — what the places of a script are for `Told`

A place names its variables as they are written, and what was read for it names their tables; `varTableOf` leads from one to the other.

For processing outside the script, `Desk.effectsAt` says what the contracts of the project declare for the statement at a place. It rests on the text of the statement and on the contracts, not on anything that was read for the place, and it does not use the
function that writes the statements (`GoogleSql.Tree.effectPieces`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part)
open Flowtract.GoogleSql.Tree.Reference (PlaceKind Effect Effects)

/-- 意味: ジョブ `j` の変数 `n` のテーブルの名前（`Scope.varTable`）。例: 0 番のジョブの `Cutoff` では `@0:cutoff`。 -/
def varTableOf (j : Nat) (n : String) : String := "@" ++ toString j ++ ":" ++ GoogleSql.Tree.variableKey n

/-- 意味: 契約の述べる効果 `s` の関数。解析器の答えの中での名前と、読むテーブル。 -/
def Desk.effectOf (t : Desk) (s : GoogleSql.Tree.Served) : Effect where
  names := ((externs t.contracts).filter fun e => e.spelling.any (·.name == s.fn)).map (·.name)
  reads := s.effect.reads

/-- 意味: 名前 `process` の処理について、契約の述べる効果の全部。`target?` は、`i` 番目の結果が入る変数。契約が無いか、結果の入る変数が無ければ「なし」。 -/
def Desk.declared (t : Desk) (j : Nat) (process : String) (computed : Bool) (args : Nat) (target? : Nat → Option String) : Option Effects :=
  let mine := t.served.filter (·.effect.statement == process)
  let gets := mine.filterMap fun s => match s.effect.gives with | .result i => some ((target? i).map fun v => (t.effectOf s, varTableOf j v)) | _ => none
  if mine.isEmpty || gets.any (·.isNone) then none else some
    { process, computed, args
      quiets := (mine.filter (·.effect.gives == .nothing)).map t.effectOf
      gets := gets.filterMap id
      writes := mine.filterMap fun s => s.effect.gives.table?.map (t.effectOf s, ·) }

/-- 意味: 文字列が `texts` のジョブのうち `j` 番目の、場所 `a` に書かれた処理について、契約の述べる効果。CALL では手続きの名前で、`EXECUTE IMMEDIATE` では書かれたままの文で、契約を引く。ほかの場所と、契約の無い処理では「なし」。 -/
def Desk.effectsAt (t : Desk) (texts : List String) (j : Nat) (a : Part) : Option Effects :=
  let sql := texts.getD j ""
  match a.shape with
  | .outside name args _ => t.declared j name false args.length fun i => ((args[i]?).bind (GoogleSql.Tree.textAt sql)).bind GoogleSql.Tree.variableOf
  | .execute x => (GoogleSql.Tree.textAt sql a.span).bind fun whole => t.declared j whole true x.values.length (x.into[·]?)
  | _ => none

/-- 意味: ジョブ `j` のスクリプトの場所の、`Told` での役目。変数は、そのテーブルの名前で言う（`varTableOf`）。名前も、文の種類と対象も、書かれた型も、構文木だけから取る。`E` は、外の処理について契約の述べる効果（`Desk.effectsAt`）。`SET @@time_zone`、スクリプトが作った手続きの CALL、CREATE PROCEDURE、CREATE TABLE FUNCTION は、証明が扱わない `other` である。 -/
def partKind (E : Nat → Part → Option Effects) (j : Nat) (a : Part) : PlaceKind := match a.shape with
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
  | .execute x => .text x.values.length (x.into.map (varTableOf j)) (E j a)
  | .outside .. => match E j a with
    | some e => .outside e
    | none => .other
  | .defined _ | .tableFunction .. | .other _ | .call _ | .back _ | .zone _ => .other

end Flowtract.Translate
