import Flowtract.Catalog

/-!
# Principles.Purposes — what the principles are for

The purpose, the goals (one per theme of the owner's decisions) and the means, with the
principles each means needs (`Flowtract.Catalog.Purpose`).
-/

namespace Principles

open Flowtract.Catalog

def project : Flowtract.Describe.OverviewText := {
  summary := "Flowtract を開発する人と AI が、過去のオーナーの判断を使って自分で決められることと、新しく判断を求めることを見分けるための原則。条件の内容はオーナーの決定による。文はどれも実装者が書いたもので、承認を受けていない。"
  scope := "Flowtract 自身の設計・実装・レビュー・報告。"
  outOfScope := "利用者のデータパイプラインと、製品そのものに求めること。それは製品の要件である。"
  notes := "使い方と、原則の足し方は docs/development-principles.md にある。" }

def purposes : List Purpose := [
  { id := "P", kind := "purpose",
    title := "オーナーに同じことを繰り返し尋ねずに、製品の目的に沿った開発を続けられる" },
  { id := "A", kind := "goal", parent := "P", title := "製品の目的に役立つものだけを作り、残す" },
  { id := "A-m1", kind := "means", parent := "A", title := "作る前に、目的への寄与と、必要とする人を示す",
    requirements := [{ id := "A-1" }, { id := "A-2" }] },
  { id := "A-m2", kind := "means", parent := "A", title := "製品は保証できる処理を担い、保証しなくてよい探索と解釈は外に委ねる",
    requirements := [{ id := "A-3" }] },
  { id := "A-m3", kind := "means", parent := "A", title := "管理の単位を、形の似かたではなく、意味・責任・変更の理由で決める",
    requirements := [{ id := "A-4" }] },
  { id := "A-m4", kind := "means", parent := "A", title := "同じ意味の情報は 1 か所で管理し、ほかはそこから導く",
    requirements := [{ id := "A-5" }] },
  { id := "A-m5", kind := "means", parent := "A", title := "要求と保証から、実装する部分を選ぶ",
    requirements := [{ id := "A-6" }] },
  { id := "B", kind := "goal", parent := "P", title := "形式仕様が、人の求めた保証を過不足なく述べている" },
  { id := "B-m1", kind := "means", parent := "B", title := "実装からではなく、必要な保証から要件を書く",
    requirements := [{ id := "B-1" }, { id := "B-4" }, { id := "B-6" }] },
  { id := "B-m2", kind := "means", parent := "B", title := "条件ごとに、形式化するかどうかと、命題が届く範囲を明らかにする",
    requirements := [{ id := "B-2" }, { id := "B-3" }] },
  { id := "B-m3", kind := "means", parent := "B", title := "保証が当てはまる範囲を、前提で必要以上に狭めない",
    requirements := [{ id := "B-5" }] },
  { id := "C", kind := "goal", parent := "P", title := "確かでないことがあっても、危険に見合った判断で進める" },
  { id := "C-m1", kind := "means", parent := "C", title := "危険の大きさと費用を比べて、進めるか止めるかを決める",
    requirements := [{ id := "C-1" }] },
  { id := "C-m2", kind := "means", parent := "C", title := "確かめた範囲と、許可された範囲を守る",
    requirements := [{ id := "C-2" }, { id := "C-3" }] },
  { id := "D", kind := "goal", parent := "P", title := "読む人が、必要なことだけを読んで正しく判断できる" },
  { id := "D-m1", kind := "means", parent := "D", title := "画面の目的から、出す情報を選ぶ",
    requirements := [{ id := "D-1" }, { id := "D-2" }] },
  { id := "E", kind := "goal", parent := "P", title := "要件・説明・画面・コマンドの言葉が、誤解なく伝わる" },
  { id := "E-m1", kind := "means", parent := "E", title := "用語をそろえ、意味を落とさずに平易に書く",
    requirements := [{ id := "E-1" }, { id := "E-2" }] },
  { id := "F", kind := "goal", parent := "P", title := "使える範囲を保ったまま、製品もその開発も、仕事に見合う時間と資源で進む" },
  { id := "F-m1", kind := "means", parent := "F", title := "測ってから直し、制限には理由を付ける",
    requirements := [{ id := "F-1" }] },
  { id := "F-m2", kind := "means", parent := "F", title := "要らない処理をなくし、使う資源の増え方が仕事に見合う作りを選ぶ",
    requirements := [{ id := "F-2" }] },
  { id := "F-m3", kind := "means", parent := "F", title := "全体の性能を左右する処理に絞って、計算量を保証する",
    requirements := [{ id := "F-3" }] },
  { id := "G", kind := "goal", parent := "P", title := "判断待ち・検査待ち・問題の発生で、開発全体が止まらない" },
  { id := "G-m1", kind := "means", parent := "G", title := "オーナーが決めることと、実装者が決めることを分ける",
    requirements := [{ id := "G-1" }] },
  { id := "G-m2", kind := "means", parent := "G", title := "長い検査や処理を、待ち続けず、残さずに動かす",
    requirements := [{ id := "G-2" }] },
  { id := "G-m3", kind := "means", parent := "G", title := "資源の不足や問題の影響を、早く見つけて小さく抑える",
    requirements := [{ id := "G-3" }, { id := "G-4" }] },
  { id := "G-m4", kind := "means", parent := "G", title := "必要と決まった作業を、行う工程と完了の条件とともに計画に残す",
    requirements := [{ id := "G-5" }] },
  { id := "G-m5", kind := "means", parent := "G", title := "オーナーの判断を、次から自分で決められる原則にする",
    requirements := [{ id := "G-6" }] },
  { id := "G-m6", kind := "means", parent := "G", title := "証明と契約で責任を分け、繰り返す検査を減らす",
    requirements := [{ id := "G-7" }] },
  { id := "H", kind := "goal", parent := "P", title := "利用者に提供したものが、知らないうちに変わったり失われたりしない" },
  { id := "H-m1", kind := "means", parent := "H", title := "公開した版を動かさず、直すときは新しい版を出す",
    requirements := [{ id := "H-1" }] },
  { id := "H-m2", kind := "means", parent := "H", title := "利用者向けの機能を要件に書き、変える前に要件への影響を確かめる",
    requirements := [{ id := "H-2" }] }
]

end Principles
