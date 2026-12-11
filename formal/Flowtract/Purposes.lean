import Flowtract.Catalog

/-!
# Flowtract.Purposes — what the requirements of Flowtract are for

The purposes and goals of Flowtract itself, and the requirements each goal refers to
(`Catalog.Purpose`). The catalog shows this tree next to the requirements.

This is a reading aid written by the authors. It is **not** a requirement and it proves
nothing: that a goal refers to requirements whose propositions are proved does not mean
the goal is achieved, and that every requirement is referred to does not mean the
requirements are complete. A goal without requirements and a requirement without a goal
are shown as such; nothing is linked only to fill the tree. The relation "is for" is
neither a logical dependency nor a data flow.

Each entry says what it is (`kind`): the purpose, a goal (a state to reach) or a means
(how a goal is reached). The entries below a goal were written as sub-goals and are
marked as means without being reworded.

The tree has not been approved as to its meaning.
-/

namespace Flowtract.Purposes

open Flowtract.Catalog

def goals : List Purpose := [
  { id := "P", kind := "purpose", title := "データパイプラインの品質を維持しながら、開発・検証の工数を削減する",
    about := "Dataform / dbt の BigQuery 変換について、テストの作成と実行、レビュー、再検証にかかる工数を、品質を下げずに減らす。工数の削減率は仮説であり、測定していない。" },
  { id := "G1", kind := "goal", title := "要件を、厳密で機械的に検証できる形で定義できる", parent := "P",
    about := "要件の正本は Lean の命題だけである。自然言語の要件文は管理しない。" },
  { id := "G1-1", kind := "means", title := "要件を Lean の命題として書ける", parent := "G1",
    requirements := [{ id := "REQ-01" }, { id := "REQ-23" }] },
  { id := "G1-2", kind := "means", title := "要件が対象に結びつき、空でない", parent := "G1",
    requirements := [{ id := "REQ-24" }, { id := "REQ-05" }] },
  { id := "G1-3", kind := "means", title := "変更の意図を命題として書ける", parent := "G1",
    requirements := [{ id := "REQ-39" }] },
  { id := "G2", kind := "goal", title := "人が、要件の妥当性と網羅性をレビューできる", parent := "P",
    about := "要件が正しいか、不足が無いかは、形式証明では決まらない。人が判断するための材料を、推測を加えずに示す。" },
  { id := "G2-1", kind := "means", title := "要件の全体を読める", parent := "G2",
    requirements := [{ id := "REQ-03" }] },
  { id := "G2-2", kind := "means", title := "要件の変化を見落とさない", parent := "G2",
    requirements := [{ id := "REQ-43" }] },
  { id := "G2-3", kind := "means", title := "Lean に習熟していなくても読める", parent := "G2",
    requirements := [{ id := "REQ-45" }] },
  { id := "G3", kind := "goal", title := "SQL とパイプラインが要件を満たすことを、形式的に検証できる", parent := "P" },
  { id := "G3-1", kind := "means", title := "入力を公式の成果物から取り込む", parent := "G3",
    requirements := [{ id := "REQ-06" }, { id := "REQ-26" }, { id := "REQ-21" }] },
  { id := "G3-2", kind := "means", title := "SQL の意味を保って変換する", parent := "G3",
    requirements := [{ id := "REQ-07" }, { id := "REQ-32" }] },
  { id := "G3-3", kind := "means", title := "対応していないものは拒否する", parent := "G3",
    requirements := [{ id := "REQ-31" }, { id := "REQ-33" }, { id := "REQ-34" }] },
  { id := "G3-4", kind := "means", title := "証明が健全である", parent := "G3",
    requirements := [{ id := "REQ-08" }, { id := "REQ-09" }, { id := "REQ-13" }, { id := "REQ-25" }, { id := "REQ-29" }] },
  { id := "G4", kind := "goal", title := "不要なテストと再証明を減らせる", parent := "P" },
  { id := "G4-1", kind := "means", title := "一致する証明だけを再利用する", parent := "G4",
    requirements := [{ id := "REQ-04" }, { id := "REQ-14" }, { id := "REQ-15" }] },
  { id := "G4-2", kind := "means", title := "変更の影響範囲だけを検証する", parent := "G4",
    requirements := [{ id := "REQ-35" }, { id := "REQ-36" }, { id := "REQ-37" }, { id := "REQ-38" }, { id := "REQ-40" }] },
  { id := "G4-3", kind := "means", title := "テストを証明で置き換える", parent := "G4",
    requirements := [{ id := "REQ-27" }] },
  { id := "G5", kind := "goal", title := "証明結果と、その範囲を、取り違えずに把握できる", parent := "P" },
  { id := "G5-1", kind := "means", title := "判定と報告を取り違えない", parent := "G5",
    requirements := [{ id := "REQ-12" }, { id := "REQ-16" }, { id := "REQ-41" }] },
  { id := "G5-2", kind := "means", title := "前提と反例が見える", parent := "G5",
    requirements := [{ id := "REQ-09" }, { id := "REQ-10" }, { id := "REQ-11" }] },
  { id := "G5-3", kind := "means", title := "CI で判定に使える", parent := "G5",
    requirements := [{ id := "REQ-17" }] },
  { id := "G6", kind := "goal", title := "実際の業務環境で、安全に使える", parent := "P" },
  { id := "G6-1", kind := "means", title := "壊さない、漏らさない", parent := "G6",
    requirements := [{ id := "REQ-19" }, { id := "REQ-20" }, { id := "REQ-30" }] },
  { id := "G6-2", kind := "means", title := "結果を独立に確かめられる", parent := "G6",
    requirements := [{ id := "REQ-18" }, { id := "REQ-13" }] },
  { id := "G6-3", kind := "means", title := "時間内に終わるか、不明として終わる", parent := "G6",
    requirements := [{ id := "REQ-28" }] }]

end Flowtract.Purposes
