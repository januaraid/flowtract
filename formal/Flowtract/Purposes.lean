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

Each entry says what it is (`kind`) and answers one question: the purpose says why, a
goal says which state is to be reached, a means says how that state is reached. A
requirement listed under a means is something that means needs in order to work; why it
is needed is the requirement's own `purpose` text, which is not repeated here.

The tree has not been approved as to its meaning.
-/

namespace Flowtract.Purposes

open Flowtract.Catalog

def goals : List Purpose := [
  { id := "P", kind := "purpose", title := "データパイプラインの品質を維持しながら、開発・検証の工数を削減する",
    about := "Dataform / dbt の BigQuery 変換について、テストの作成と実行、レビュー、再検証にかかる工数を、品質を下げずに減らす。工数の削減率は仮説であり、測定していない。" },
  { id := "G1", kind := "goal", title := "要件を、厳密で機械的に検証できる形で定義できる", parent := "P",
    about := "要件の正本は Lean の命題だけである。自然言語の要件文は管理しない。" },
  { id := "G1-1", kind := "means", title := "要件を Lean の命題として書く", parent := "G1",
    about := "自然言語の要件文は読み方が分かれ、機械的に検証できない。外部の AI と人が、要件を Lean の命題として書く。",
    requirements := [{ id := "REQ-01" }, { id := "REQ-23" }] },
  { id := "G1-2", kind := "means", title := "検証する命題を、対象と保存された要件に結びつける", parent := "G1",
    about := "命題が対象や保存された要件に結びついていないと、何も確かめずに合格になりうる。",
    requirements := [{ id := "REQ-24" }] },
  { id := "G1-3", kind := "means", title := "変更の意図を命題として書く", parent := "G1",
    about := "挙動を変える変更では、どこを比べ、どこを比べないかを、命題として書く。",
    requirements := [{ id := "REQ-39" }] },
  { id := "G2", kind := "goal", title := "人が、要件の妥当性と網羅性をレビューできる", parent := "P",
    about := "要件が正しいか、不足が無いかは、形式証明では決まらない。人が判断するための材料を、推測を加えずに示す。" },
  { id := "G2-1", kind := "means", title := "要件の全体を、書かれたとおりに示す", parent := "G2",
    about := "人が判断できるのは、読めたものについてだけである。",
    requirements := [{ id := "REQ-03" }] },
  { id := "G2-2", kind := "means", title := "要件の変化を、2 つの版の比較で示す", parent := "G2",
    about := "変わったところを見落とすと、変更後の要件はレビューされないままになる。",
    requirements := [{ id := "REQ-43" }] },
  { id := "G2-3", kind := "means", title := "命題を、Lean に習熟していなくても読める形で示す", parent := "G2",
    about := "読めなければ、レビューは形式化した者を信じることに置き換わる。",
    requirements := [{ id := "REQ-45" }] },
  { id := "G3", kind := "goal", title := "SQL とパイプラインが要件を満たすことを、形式的に検証できる", parent := "P",
    about := "試した入力だけでなく、前提を満たすすべての入力について、要件が成り立つことを証明で確かめる。" },
  { id := "G3-1", kind := "means", title := "検証の入力を、推測せずに、公式の成果物から取り込む", parent := "G3",
    about := "証明が実際のパイプラインについてのものであるためには、検証するものが、実際に動くものと同じでなければならない。",
    requirements := [{ id := "REQ-05" }, { id := "REQ-06" }, { id := "REQ-26" }, { id := "REQ-21" }] },
  { id := "G3-2", kind := "means", title := "SQL を、意味を保ったまま証明の対象に変換する", parent := "G3",
    about := "証明するのは SQL を変換したものなので、変換が意味を変えれば、証明は SQL について何も言わない。",
    requirements := [{ id := "REQ-07" }, { id := "REQ-32" }] },
  { id := "G3-3", kind := "means", title := "対応している範囲を定め、範囲の外は拒否する", parent := "G3",
    about := "意味を定めていない SQL を、近い意味で置き換えて証明すると、誤った合格になる。",
    requirements := [{ id := "REQ-31" }, { id := "REQ-33" }, { id := "REQ-34" }] },
  { id := "G3-4", kind := "means", title := "証明済みと判定するのを、要件そのものの、中身のある証明に限る", parent := "G3",
    about := "別の命題の証明、隠れた前提に依る証明、不完全な証明、矛盾した前提からの証明は、要件を確かめていない。",
    requirements := [{ id := "REQ-08" }, { id := "REQ-09" }, { id := "REQ-13" }, { id := "REQ-25" }, { id := "REQ-29" }] },
  { id := "G3-5", kind := "means", title := "証明した定義を、製品でそのまま実行する", parent := "G3",
    about := "形式仕様について証明したことが製品に当てはまるのは、製品が形式仕様の定義どおりに動くときだけである。",
    requirements := [{ id := "REQ-22" }] },
  { id := "G4", kind := "goal", title := "不要なテストと再証明を減らせる", parent := "P",
    about := "工数を減らすのは、証明で置き換えられるテストと、やり直さなくてよい証明である。減らしてよい場合を定める。" },
  { id := "G4-1", kind := "means", title := "対象と一致する証拠だけを使い、一致する証明は再利用する", parent := "G4",
    about := "証明をやり直さずに済ませるには、既にある証拠が何についてのものかが、取り違えなく分からなければならない。",
    requirements := [{ id := "REQ-04" }, { id := "REQ-14" }, { id := "REQ-15" }] },
  { id := "G4-2", kind := "means", title := "変更の影響する範囲だけを検証し、残りは挙動の保存を証明する", parent := "G4",
    about := "変更のたびに全要件を証明し直さずに済ませる。",
    requirements := [{ id := "REQ-35" }, { id := "REQ-36" }, { id := "REQ-37" }, { id := "REQ-38" }, { id := "REQ-40" }] },
  { id := "G4-3", kind := "means", title := "証明と前提の確認で保証された性質のテストを省く", parent := "G4",
    about := "テストを省いてよいのは、証明があり、その前提が実際のデータで確かめられているときである。",
    requirements := [{ id := "REQ-27" }, { id := "REQ-10" }] },
  { id := "G5", kind := "goal", title := "証明結果と、その範囲を、取り違えずに把握できる", parent := "P",
    about := "何が確かめられ、何が確かめられていないかを取り違えると、確かめていないものを信頼することになる。" },
  { id := "G5-1", kind := "means", title := "判定を区別し、判定と食い違わない報告を出す", parent := "G5",
    requirements := [{ id := "REQ-12" }, { id := "REQ-16" }, { id := "REQ-41" }] },
  { id := "G5-2", kind := "means", title := "証明が依る前提と、見つかった反例を示す", parent := "G5",
    about := "証明は前提つきの結論である。前提が何で、実際に成り立っているか、成り立たない場合は何が反例かを示す。",
    requirements := [{ id := "REQ-09" }, { id := "REQ-10" }, { id := "REQ-11" }] },
  { id := "G5-3", kind := "means", title := "CI が終了コードだけで判定できるようにする", parent := "G5",
    requirements := [{ id := "REQ-17" }] },
  { id := "G6", kind := "goal", title := "実際の業務環境で、安全に使える", parent := "P" },
  { id := "G6-1", kind := "means", title := "利用者のデータと環境を、壊さず、外に出さない", parent := "G6",
    requirements := [{ id := "REQ-19" }, { id := "REQ-20" }, { id := "REQ-30" }] },
  { id := "G6-2", kind := "means", title := "結果を、作った者を信頼せずに確かめ直せるようにする", parent := "G6",
    requirements := [{ id := "REQ-18" }, { id := "REQ-13" }] },
  { id := "G6-3", kind := "means", title := "結論が出ないときは、不明として終わらせる", parent := "G6",
    requirements := [{ id := "REQ-28" }] }]

end Flowtract.Purposes
