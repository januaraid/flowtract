import Flowtract.GoogleSql.Tree.Script.Checked
import Flowtract.Translate.Scripts

/-!
# Flowtract.Translate.ReadJobs — the statements of a script, read once more

`Desk.readJobs` reads the statements of a script once more, with the element of the list each belongs to. The two checks of a script rest on it: `followed` (the statements written for the branches) and `Desk.shapes` (the shape of the whole script).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope ReadStmt ReadJob Part)

/-! ## Reading once more -/

/-- 意味: ジョブの文 `its` を順に、変数と関数の呼び出しを残したまま読んだもの。文ごとの並びと、最後の文の後に見えるもの。答えが無いか、読めなければ「なし」。 -/
def Desk.entries (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → Option (List (List ReadStmt) × Scope)
  | _, s, [] => some ([], s)
  | k, s, it :: its =>
    match t.statement j k s it with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match t.reads s it m, (widened s it).original t.env s (t.view it m) with
        | .ok (_, s'), .ok (os, ds) => match (widened s it).behind s os with
          | .ok gs => (t.entries j (k + 1) s' its).map fun y => (gs.map (⟨(s.hiding it.hides).types, ds, ·⟩) :: y.1, y.2)
          | .error _ => none
        | _, _ => none
      | _ => none

/-- 意味: スクリプトを順に読み、ジョブごとに、分岐の無い並びと、その要素ごとの、読んだ文を返す。読めなければ「なし」。 -/
def Desk.readJobs (t : Desk) : Nat → Scope → List String → Option (List (ReadJob Part))
  | _, _, [] => some []
  | j, s, text :: texts =>
    match t.parse j text with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match GoogleSql.Tree.Script.grouped t.served (t.joined j) text m with
        | .error _ => none
        | .ok (ops, gs) =>
          let its := gs.map List.flatten
          match t.entries j 0 s its.flatten with
          | none => none
          | some (es, s') => (t.readJobs (j + 1) s'.nextJob texts).map fun js => (ops, (GoogleSql.Tree.chunks (its.map (·.length)) es).map List.flatten) :: js
      | _ => none

end Flowtract.Translate
