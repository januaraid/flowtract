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

The tree is the restructuring proposal of 2026-12-12 (`docs/requirement-restructuring.md`).
It has not been approved as to its meaning.
-/

namespace Flowtract.Purposes

open Flowtract.Catalog

def goals : List Purpose := [
  { id := "P", kind := "purpose", title := "データパイプラインの品質を維持しながら、開発・検証の工数を削減する",
    about := "Dataform / dbt の BigQuery 変換について、テストの作成と実行、レビュー、再検証にかかる工数を、品質を下げずに減らす。工数の削減率は仮説であり、測定していない。この目的のツリーは 2026-12-12 の再構成案で、承認されていない。" },
  { id := "G1", kind := "goal", title := "要件を、厳密で機械的に検証できる形で定義できる", parent := "P",
    about := "要件の正本は Lean の命題だけである。自然言語の要件文は管理しない。要件は最終テーブルごとに 1 つの体系として持ち、一部だけを形式化した段階から使える。" },
  { id := "G1-1", kind := "means", title := "要件を Lean の命題として書く", parent := "G1",
    about := "自然言語の要件文は読み方が分かれ、機械的に検証できない。外部の AI と人が、要件を Lean の命題として書く。定義と依存の管理には Lean が備える仕組みを使い、Flowtract 独自の管理の仕組みを重ねて作らない。",
    requirements := [{ id := "REQ-01" }, { id := "REQ-46" }, { id := "REQ-47" }] },
  { id := "G2", kind := "goal", title := "人が、要件の妥当性と網羅性を効率的にレビューできる", parent := "P",
    about := "要件が正しいか、不足が無いかは、形式証明では決まらない。人が判断するための材料を、推測を加えずに示す。" },
  { id := "G2-1", kind := "means", title := "要件体系の全体を俯瞰できるように示す", parent := "G2",
    about := "人が判断できるのは、読めたものについてだけである。",
    requirements := [{ id := "REQ-03" }] },
  { id := "G2-2", kind := "means", title := "要件の変更の内容を、2 つの版の比較で示す", parent := "G2",
    about := "変わったところを見落とすと、変更後の要件はレビューされないままになる。",
    requirements := [{ id := "REQ-43" }] },
  { id := "G2-3", kind := "means", title := "個々の形式仕様を、Lean に習熟していなくても理解できる形で示す", parent := "G2",
    about := "読めなければ、レビューは形式化した者を信じることに置き換わる。",
    requirements := [{ id := "REQ-45" }] },
  { id := "G3", kind := "goal", title := "SQL とパイプラインが要件を満たすことを、形式的に検証できる", parent := "P",
    about := "試した入力だけでなく、前提を満たすすべての入力について、要件が成り立つことを証明で確かめる。検証するのは、現行の要件体系にある形式化済みの条件のすべてで、対象は最終テーブルの依存閉包の全体である。" },
  { id := "G3-1", kind := "means", title := "検証に必要な入力を、公式のコンパイル成果物から忠実に取り込む", parent := "G3",
    about := "証明が実際のパイプラインについてのものであるためには、検証するものが、実際に動くものと同じでなければならない。",
    requirements := [{ id := "REQ-05" }, { id := "REQ-06" }, { id := "REQ-21" }, { id := "REQ-26" }] },
  { id := "G3-2", kind := "means", title := "SQL とパイプラインを、意味を保ったまま形式モデルに変換する", parent := "G3",
    about := "証明するのは変換したものなので、変換が意味を変えれば、証明は実際のパイプラインについて何も言わない。SQL の式だけでなく、パイプラインの実行の意味論も対象である。",
    requirements := [{ id := "REQ-07" }, { id := "REQ-32" }] },
  { id := "G3-3", kind := "means", title := "対応している範囲を定め、検証できないものを誤って受理しない", parent := "G3",
    about := "意味を定めていない処理を、近い意味や推測で置き換えて証明すると、誤った合格になる。外部の処理は、明示された契約に基づいて検証する。",
    requirements := [{ id := "REQ-31" }, { id := "REQ-33" }, { id := "REQ-34" }] },
  { id := "G3-4", kind := "means", title := "形式命題と証明を、作った者に依らず、健全に検査する", parent := "G3",
    about := "証明と反例を作るのは外部の AI か人で、Flowtract は検査する。別の命題の証明、仕様に無い前提に依る証明、不完全な証明、矛盾した前提からの証明は、要件を確かめていない。AI 自身の報告を根拠にせず、Lean のカーネルで検査する。",
    requirements := [{ id := "REQ-08" }, { id := "REQ-09" }, { id := "REQ-13" }, { id := "REQ-18" }, { id := "REQ-23" }, { id := "REQ-24" }, { id := "REQ-25" }] },
  { id := "G3-5", kind := "means", title := "証明した定義を、製品でそのまま実行する", parent := "G3",
    about := "形式仕様について証明したことが製品に当てはまるのは、製品が形式仕様の定義どおりに動くときだけである。",
    requirements := [{ id := "REQ-22" }] },
  { id := "G4", kind := "goal", title := "不要なテストと再証明を減らせる", parent := "P",
    about := "工数を減らすのは、やり直さなくてよい証明と、証明で成立が確かめられた性質についてのテストである。どのテストを省くかは、利用者が判断する。" },
  { id := "G4-1", kind := "means", title := "既存の証明を再利用する", parent := "G4",
    about := "証明の再利用は、独立した検証方式ではなく、通常の要件検証の中で工数を減らす手段である。再利用するには、既にある証拠が何についてのものかが、取り違えなく分からなければならない。",
    requirements := [{ id := "REQ-04" }, { id := "REQ-14" }, { id := "REQ-15" }] },
  { id := "G4-2", kind := "means", title := "変更の前後の実装の等価性を証明する", parent := "G4",
    about := "リファクタリング、性能の改善、形式仕様が整っていない既存のパイプラインへの導入で、挙動が変わっていないことを確かめる。通常の要件検証とは別の検証目的である。",
    requirements := [{ id := "REQ-38" }, { id := "REQ-39" }] },
  { id := "G4-3", kind := "means", title := "形式証明で確かめられた性質と、別に確かめる必要がある条件を、明確にする", parent := "G4",
    about := "テストを省いてよいかどうかを判断するには、何が証明され、その証明が何を前提にし、どの前提を外部で確かめる必要があるかが分からなければならない。Flowtract は、その根拠を示すところまでを受け持つ。",
    requirements := [{ id := "REQ-10" }, { id := "REQ-27" }] },
  { id := "G5", kind := "goal", title := "証明結果と、その範囲を、取り違えずに把握できる", parent := "P",
    about := "何が確かめられ、何が確かめられていないかを取り違えると、確かめていないものを信頼することになる。" },
  { id := "G5-1", kind := "means", title := "証明結果を明確に報告する", parent := "G5",
    about := "形式化された条件の結果は、証明済み・未証明・反例ありを基本とする。前提、形式化されていない条件、検証が完了しなかった理由は、結果とは別に示す。",
    requirements := [{ id := "REQ-12" }, { id := "REQ-16" }] },
  { id := "G5-2", kind := "means", title := "前提と反例を、理解できる形で示す", parent := "G5",
    about := "証明は前提つきの結論である。前提が何で、どれを外部で確かめる必要があるか、成り立たない場合は何が反例かを示す。形式モデルの上の反例を、実データの違反と取り違えない。",
    requirements := [{ id := "REQ-10" }, { id := "REQ-11" }] },
  { id := "G5-3", kind := "means", title := "CI から、技術的な検証結果を利用できるようにする", parent := "G5",
    about := "リリースしてよいかどうかの判定と承認は、外部の CI/CD と組織が受け持つ。",
    requirements := [{ id := "REQ-17" }] },
  { id := "G6", kind := "goal", title := "実際の業務環境で、安全に使える", parent := "P",
    about := "実行時の安全性に限る。証明の検査の健全性は G3 が受け持つ。" },
  { id := "G6-1", kind := "means", title := "利用者のファイルを意図せず変更せず、外部とも実データとも通信しない", parent := "G6",
    requirements := [{ id := "REQ-19" }, { id := "REQ-20" }] },
  { id := "G6-2", kind := "means", title := "非信頼のコードを、隔離された環境で処理する", parent := "G6",
    requirements := [{ id := "REQ-30" }] },
  { id := "G6-3", kind := "means", title := "計算資源を制限し、安全に処理を終える", parent := "G6",
    requirements := [{ id := "REQ-28" }] }]

end Flowtract.Purposes
