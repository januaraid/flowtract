import Flowtract.Translate.Phases
import Flowtract.Translate.Declare
import Flowtract.GoogleSql.Tree.Obstacles

/-!
# Flowtract.Translate.Stops — reasons of the reading and the conversion, as the end of a run
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Refusals)

/-! ## Refusals -/

/-- What a list of reasons does not say. -/
def moreText : String :=
  " There can be more: the first node that cannot be handled ends the run, the nodes after it are not looked at, and what surrounds these places is examined only in part."

/-- 意味: 解析木の読み取りか変換が断った理由のすべてを、実行の終わりにする。対応範囲の外の理由が 1 つでもあれば終了コード 4、
木の不整合だけなら道具の失敗（終了コード 5）。`more` は、木の外で分かった、対応範囲の外の理由。 -/
def stopReasons {α : Type} (node : String) (r : Refusals) (more : List String := []) : M α :=
  let texts := ((r.all.filter (·.kind = .unsupported)).map (·.describe) ++ more).eraseDups
  match texts with
  | [] => stopFailed ("node " ++ node ++ ": " ++ "; ".intercalate (r.all.map (·.describe)).eraseDups)
  | t :: ts =>
    .error (.stopped (.unsupported (.artifact ((t :: ts).map (node, "SQL", ·))))
      ("outside the supported range: " ++ node ++ ": SQL: " ++ "; ".intercalate (t :: ts) ++ "." ++ moreText ++ GoogleSql.unsupportedAdvice))

/-- The analyzer cannot be asked. -/
def stopAsk {α : Type} (node : String) (l : List AskRefusal) : M α :=
  let text := "; ".intercalate (l.map (·.describe))
  if l.any fun | .table (.unknownType ..) => true | .contract r => r.beyond | _ => false then
    stopUnsupported node "a declaration the analyzer does not take" text
  else stopInput text

theorem stopAsk_ne {α : Type} {node : String} {l : List AskRefusal} {x : α} : stopAsk node l ≠ .ok x := by
  unfold stopAsk; dsimp only; split <;> nofun

theorem stopReasons_ne {α : Type} {node : String} {r : GoogleSql.Tree.Refusals} {l : List String} {x : α} : stopReasons node r l ≠ .ok x := by
  unfold stopReasons; dsimp only; split <;> nofun

end Flowtract.Translate
