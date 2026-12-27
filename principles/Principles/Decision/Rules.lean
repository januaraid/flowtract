import Principles.Decision.Model

/-!
# Principles.Decision.Rules — the rules of decision, one table over all conditions

Every condition of every principle has one row here, in the order of `Principles.requirements`
(`Principles.Decision.every_condition_is_classified`): how far it can be applied by a machine, and,
where it can, the rules themselves. The registered rules are the rules of the rows, so a rule
always has its condition, and no condition can be forgotten when a principle is added: the
project does not build without its row.

The assignment and the wording are the implementer's and not approved.
-/

namespace Principles.Decision

/-- 意味: 原則の条件を、判断にどう当てはめられるか。 -/
inductive Use where
  /-- Holds by its own proposition; nothing has to be stated. -/
  | fixed
  /-- Applied by rules, once the facts are stated. -/
  | byFacts
  /-- Needs a judgement of meaning by a person or an AI. -/
  | judged
  /-- Could be written down, but would guarantee nothing. -/
  | notWorth
  deriving DecidableEq, Repr

/-- 意味: 条件 1 つの行。原則の番号、条件の順番と文の初め、当てはめ方、その理由か規則。 -/
structure Row where
  principle : String
  number : Nat
  start : String
  use : Use
  why : String := ""
  rules : List Rule := []

def rows : List Row := [
  { principle := "A-1", number := 1, start := "設計の案は、製品の目的の達成", use := .judged
    why := "目的への寄与の大きさは、案の中身を読まないと比べられない。" },
  { principle := "A-1", number := 2, start := "仕組み・件数・割合・今ある作", use := .judged
    why := "目的への寄与の大きさは、案の中身を読まないと比べられない。" },
  { principle := "A-2", number := 1, start := "管理するものや仕組みを増やす", use := .byFacts,
    rules := [
      { key := "mechanism-need", effect := .investigate
        applies := .both (.is .addsMechanism) (.no .needNamed)
        why := "増やす仕組みを必要とする人と場面が示されていない。" }] },
  { principle := "A-2", number := 2, start := "「将来使うかもしれない」だけ", use := .judged
    why := "「使うかもしれない」だけかどうかは、理由の文の意味を読んで分かる。必要とする人と場面の有無は、条件 1 の規則が問う。" },
  { principle := "A-2", number := 3, start := "新しい仕組みを足す前に、今あ", use := .judged
    why := "今ある仕組みで足りるかは、中身を読んで分かる。必要とする人と場面の有無は、条件 1 の規則が問う。" },
  { principle := "A-3", number := 1, start := "製品には、決定論的に検査・導", use := .judged
    why := "どの処理が決定論的に確かめられるか、保証が要るかは、処理の意味の解釈である。" },
  { principle := "A-3", number := 2, start := "探索・仮説形成・意味の解釈の", use := .judged
    why := "どの処理が決定論的に確かめられるか、保証が要るかは、処理の意味の解釈である。" },
  { principle := "A-3", number := 3, start := "外部 AI が作ったもののう", use := .judged
    why := "どの処理が決定論的に確かめられるか、保証が要るかは、処理の意味の解釈である。" },
  { principle := "A-3", number := 4, start := "決定論的な探索の手順を、探索", use := .judged
    why := "どの処理が決定論的に確かめられるか、保証が要るかは、処理の意味の解釈である。" },
  { principle := "A-4", number := 1, start := "意味・仕様・責任・変更の理由", use := .judged
    why := "意味・責任・変更の理由が独立しているかは、形からは決まらない。" },
  { principle := "A-4", number := 2, start := "共通化するのは、共通である根", use := .judged
    why := "意味・責任・変更の理由が独立しているかは、形からは決まらない。" },
  { principle := "A-4", number := 3, start := "コードの重複を減らすこと自体", use := .judged
    why := "意味・責任・変更の理由が独立しているかは、形からは決まらない。" },
  { principle := "A-4", number := 4, start := "名前とモジュールの構成から、", use := .judged
    why := "意味・責任・変更の理由が独立しているかは、形からは決まらない。" },
  { principle := "A-5", number := 1, start := "意味が同じ情報の正本は、原則", use := .judged
    why := "2 つの記述が同じ意味かどうかは、機械的には決まらない。" },
  { principle := "A-5", number := 2, start := "ほかの用途で要るときは、正本", use := .judged
    why := "2 つの記述が同じ意味かどうかは、機械的には決まらない。" },
  { principle := "A-5", number := 3, start := "機械的に導けないか、導くと複", use := .judged
    why := "2 つの記述が同じ意味かどうかは、機械的には決まらない。" },
  { principle := "A-6", number := 1, start := "実装する機能・処理・状態・依存関係", use := .byFacts,
    rules := [
      { key := "part-need", effect := .investigate
        applies := .both (.is .changesPart) (.no .partNeeded)
        why := "足すか変える部分を必要とする要求か保証、または作る情報を使う人か処理が、示されていない。" }] },
  { principle := "A-6", number := 2, start := "同じ要求と保証を満たせる案が複数", use := .judged
    why := "どの案が単純かと、案が同じ要求と保証を満たすかは、案の中身を読み比べて分かる。" },
  { principle := "B-1", number := 1, start := "利用者の要求と新しい製品仕様", use := .judged
    why := "要求が条件に書かれているかは、要求の文と条件の文の意味を比べて分かる。" },
  { principle := "B-1", number := 2, start := "要件と実装・証明の食い違いが", use := .byFacts,
    rules := [
      { key := "weaken-checked", effect := .investigate
        applies := .both (.is .changesRequirement) (.no .neededChecked)
        why := "要件を変える前に、本来必要な保証が確かめられていない。" }] },
  { principle := "B-1", number := 3, start := "形式化できないことや、すでに", use := .byFacts,
    rules := [
      { key := "drop-for-form", effect := .forbid
        applies := .is .dropsForForm
        why := "形式化できないことや実装済みであることは、要求を除く理由にならない。" }] },
  { principle := "B-1", number := 4, start := "要求の削除・統合・弱体化を区", use := .byFacts,
    rules := [
      { key := "requirement-change", effect := .owner
        applies := .undecided .changesRequirement
        why := "要件か条件の意味が変わり、それを決めた記録が無い。" }] },
  { principle := "B-2", number := 1, start := "形式化によって実質的な保証が", use := .judged
    why := "実質的な保証が得られるかは、命題の意味の判断である。" },
  { principle := "B-2", number := 2, start := "命題の無い判断原則の条件には", use := .fixed },
  { principle := "B-2", number := 3, start := "命題の無い製品要件の条件には", use := .fixed },
  { principle := "B-2", number := 4, start := "命題の無い製品要件の条件には", use := .fixed },
  { principle := "B-2", number := 5, start := "形式化した割合や定理の数を、", use := .judged
    why := "件数が成果として使われているかは、報告の文の意味による。" },
  { principle := "B-2", number := 6, start := "定義の言い換えや、示したいこ", use := .judged
    why := "言い換えに過ぎないかは、命題と定義の意味を読んで分かる。" },
  { principle := "B-2", number := 7, start := "AI や人の「確認した」とい", use := .judged
    why := "仮定が申告に当たるかは、その仮定の意味による。" },
  { principle := "B-3", number := 1, start := "条件は、形式化したかどうかを", use := .judged
    why := "文のどこまでを命題が述べるかは、自然言語と命題の対応の判断である。" },
  { principle := "B-3", number := 2, start := "一部だけを形式化した条件を、", use := .judged
    why := "文のどこまでを命題が述べるかは、自然言語と命題の対応の判断である。" },
  { principle := "B-4", number := 1, start := "要件や条件を統合・分割するか", use := .judged
    why := "要求の意味が重なるかは、文の意味の判断である。" },
  { principle := "B-4", number := 2, start := "同じ実装や定理が複数の要求を", use := .byFacts,
    rules := [
      { key := "merge-for-proof", effect := .forbid
        applies := .is .mergesForProof
        why := "同じ定理や実装が満たすことだけでは、要求をまとめる理由にならない。" }] },
  { principle := "B-4", number := 3, start := "目的・目標・手段・要件・条件", use := .judged
    why := "構造を変えた理由が要求の側にあるかは、理由の文を読んで分かる。" },
  { principle := "B-5", number := 1, start := "証明を楽にするためだけの前提", use := .judged
    why := "もっと弱い前提で足りるかは、一般には機械的に決まらない。" },
  { principle := "B-5", number := 2, start := "実装の不備を、前提を足すこと", use := .byFacts,
    rules := [
      { key := "hide-fault", effect := .forbid
        applies := .is .hidesFault
        why := "不備を前提で隠すことは、原則が禁じている。" }] },
  { principle := "B-5", number := 3, start := "前提を足したときは、保証の対", use := .byFacts,
    rules := [
      { key := "narrower-range", effect := .owner
        applies := .both (.undecided .narrowsRange)
          (.both (.not .environmentPremise) (.not .externalByContract))
        why := "保証が当てはまる範囲が狭くなり、それを認めた決定の記録が無く、条件 5 と 6 が実装者に任せたものでもない。" }] },
  { principle := "B-5", number := 4, start := "実行環境の公式の仕様が保証す", use := .judged
    why := "公式の仕様がその性質を保証しているかは、文書を読んで分かる。範囲が狭くなるかは、条件 3 の規則が問う。" },
  { principle := "B-5", number := 5, start := "製品が自分で加える前提は、製品", use := .byFacts,
    rules := [
      { key := "environment-premise", effect := .delegate
        applies := .both (.is .narrowsRange) .environmentPremise
        why := "加えるのは、製品が想定する実行環境に共通の前提で、根拠・弱さ・適用・示し方の条件をすべて満たす。" }] },
  { principle := "B-5", number := 6, start := "検証対象の処理によって生成され", use := .byFacts,
    rules := [
      { key := "exempt-hard", effect := .forbid
        applies := .is .exemptsHard
        why := "検証が困難であることは、本来検証対象である処理を外部に変える理由にならない。" },
      { key := "external-by-contract", effect := .delegate
        applies := .externalByContract
        why := "検証対象の処理が作らない外部のものを、必要な契約を明示して扱い、検証していないことと依存する契約を報告する。" }] },
  { principle := "B-5", number := 7, start := "検証の結果が依存する前提は、出", use := .judged
    why := "依存する前提がすべて挙がっているかは、定理の仮定と報告を読み比べて分かる。" },
  { principle := "B-5", number := 8, start := "外部の契約を扱う機能を加えるこ", use := .judged
    why := "2 つを取り違えていないかは、文の意味による。機能を加えることは条件 6 の規則が、契約の成立を認めることは C-2 の条件 1 の規則が問う。" },
  { principle := "B-5", number := 9, start := "公式の仕様と検証対象の情報から", use := .byFacts,
    rules := [
      { key := "asks-knowable", effect := .forbid
        applies := .is .asksKnowable
        why := "公式の仕様と検証対象の情報から決められることは、厳密な意味論か、保守的な意味論か、契約で扱う。どれも安全にできない場合に限り、未対応として断る。" }] },
  { principle := "B-6", number := 1, start := "技術的な実現方式の変更と、利", use := .judged
    why := "文の違いが作り方だけのものかは、両方の意味を読み比べて分かる。" },
  { principle := "B-6", number := 2, start := "1 つの定理の文が弱くなるこ", use := .judged
    why := "定理が支えていた保証をたどる仕事で、事項ごとの答えは「保証が弱くなる」の質問に書く。" },
  { principle := "B-6", number := 3, start := "安全側の近似で対応範囲や成立", use := .judged
    why := "近似が実際の振る舞いをすべて含むかは、意味の判断である。" },
  { principle := "C-1", number := 1, start := "はっきりした許可や断定できる", use := .byFacts,
    rules := [
      { key := "stop-on-doubt", effect := .forbid
        applies := .is .stopsOnDoubt
        why := "確かでないことだけを理由に、作業を止めない。" }] },
  { principle := "C-1", number := 2, start := "確かでないことがあるのと、具", use := .judged
    why := "危険が具体的かどうかは、述べている内容による。" },
  { principle := "C-1", number := 3, start := "信頼できる先行事例と一般的な", use := .judged
    why := "先行事例が信頼でき、当てはまるかは、事例の中身による。" },
  { principle := "C-1", number := 4, start := "調査や対策を足すかどうかは、", use := .judged
    why := "起こりやすさ・影響・費用の見積もりは、数にできる根拠がまだ無い。" },
  { principle := "C-1", number := 5, start := "作業を止めるときにも、それに", use := .judged
    why := "根拠が作業の停止に見合うかは、程度の判断である。" },
  { principle := "C-1", number := 6, start := "内部の意味を確定できない処理", use := .judged
    why := "約束として過不足なく書けるかは、処理の意味の判断である。書いた契約の扱いは、製品の形式仕様が定める。" },
  { principle := "C-1", number := 7, start := "仕様に反する動作や、起こる根", use := .judged
    why := "起こる根拠があるかは、仕様と観測の解釈である。" },
  { principle := "C-1", number := 8, start := "起こりうるエラーや、保証を崩", use := .judged
    why := "心配が具体的かは、内容による。" },
  { principle := "C-1", number := 9, start := "公式の仕様が複数の結果を許す動", use := .judged
    why := "モデルが、許される結果をすべて含むかは、仕様の文と定義を読み比べて分かる。" },
  { principle := "C-1", number := 10, start := "関数の決定性は、関数の名前だけ", use := .judged
    why := "結果に影響するものがすべて挙がっているかは、関数の仕様の文を読んで分かる。" },
  { principle := "C-1", number := 11, start := "既に信頼境界と認めた外部製品の", use := .judged
    why := "根拠が合理的か、根拠を超えて動作を限っていないかは、根拠とモデルを読み比べて分かる。信頼が広がるかは、G-1 の条件 5 の規則が問う。" },
  { principle := "C-2", number := 1, start := "確かでない情報を、確定した事", use := .byFacts,
    rules := [
      { key := "overclaim", effect := .forbid
        applies := .is .overclaims
        why := "確かめていないことを、確かめたこととして示さない。" }] },
  { principle := "C-2", number := 2, start := "事実、推定、採用した仮定、ま", use := .judged
    why := "事実か推定かは、書いた人が見分けて書く。" },
  { principle := "C-3", number := 1, start := "明確な禁止、重大な危険、法令", use := .byFacts,
    rules := [
      { key := "explicit-exclusion", effect := .forbid
        applies := .is .excluded
        why := "いまの指示か決定が、明示的に禁じているか対象外としている。" },
      { key := "permission", effect := .owner
        applies := .undecided .needsPermission
        why := "許可が要る操作で、許可の記録が無い。" },
      { key := "grave-danger", effect := .owner
        applies := .undecided .graveDanger
        why := "重大な危険がある。直ちに知らせ、続けるかどうかはオーナーが決める。" }] },
  { principle := "C-3", number := 2, start := "自分が作り、作り直せて、使っ", use := .judged
    why := "自分のものか、作り直せるか、使用中でないかは、場所を見て確かめる。取り返しのつかない削除は、条件 1 の規則が問う。" },
  { principle := "D-1", number := 1, start := "表示するのは、その画面の目的", use := .judged
    why := "その画面の目的に要る情報かどうかは、読む人の作業を考えて決める。" },
  { principle := "D-1", number := 2, start := "同じ情報を、操作や判断に必要", use := .judged
    why := "その画面の目的に要る情報かどうかは、読む人の作業を考えて決める。" },
  { principle := "D-1", number := 3, start := "結論を先に示し、根拠・詳細・", use := .judged
    why := "その画面の目的に要る情報かどうかは、読む人の作業を考えて決める。" },
  { principle := "D-1", number := 4, start := "業務担当者・仕様作成者・実装", use := .judged
    why := "その画面の目的に要る情報かどうかは、読む人の作業を考えて決める。" },
  { principle := "D-1", number := 5, start := "内部の作りの都合を、利用者に", use := .judged
    why := "その画面の目的に要る情報かどうかは、読む人の作業を考えて決める。" },
  { principle := "D-1", number := 6, start := "説明が要る画面は、注意書きを", use := .judged
    why := "その画面の目的に要る情報かどうかは、読む人の作業を考えて決める。" },
  { principle := "D-2", number := 1, start := "省くと保証の範囲を誤解させる", use := .judged
    why := "誤解を生むかどうかは、読む人の理解に依る。" },
  { principle := "D-2", number := 2, start := "診断や説明を短くするときに、", use := .judged
    why := "誤解を生むかどうかは、読む人の理解に依る。" },
  { principle := "E-1", number := 1, start := "同じ概念には、要件・形式仕様", use := .judged
    why := "同じ概念かどうかは、意味の判断である。" },
  { principle := "E-1", number := 2, start := "人に読ませる文は、今の業務文", use := .judged
    why := "平易かどうかは、読む人に依る。" },
  { principle := "E-2", number := 1, start := "読み下しで、違う命題を同じ文", use := .judged
    why := "製品の形式仕様が、対象とする命題について保証している（原則の補助的な定理）。開発の判断の規則にはならない。" },
  { principle := "E-2", number := 2, start := "題名や要約でも、命題の意味を", use := .judged
    why := "題名が区別を落としたかは、文の意味による。" },
  { principle := "E-2", number := 3, start := "テーブル名・列名などの業務で", use := .judged
    why := "業務の識別子か内部の名前かは、由来を知る人が見分ける。" },
  { principle := "F-1", number := 1, start := "測っていない性能の心配だけを", use := .byFacts,
    rules := [
      { key := "limit-for-speed", effect := .forbid
        applies := .is .limitForSpeed
        why := "測っていない性能の心配だけでは、使える範囲を狭める理由にならない。" }] },
  { principle := "F-1", number := 2, start := "性能の目標は設計と実装の改善", use := .judged
    why := "改善で達成したか、制限で代えたかは、変更の中身による。制限を設ける場合は、条件 1 と 4 の規則が問う。" },
  { principle := "F-1", number := 3, start := "安全や資源の枯渇を防ぐための", use := .judged
    why := "許しを述べる条件で、設けるときの求めは条件 4 の規則が問う。" },
  { principle := "F-1", number := 4, start := "制限を設けるときは、どの制限", use := .byFacts,
    rules := [
      { key := "limit-ground", effect := .investigate
        applies := .both (.is .addsLimit) (.no .limitGrounded)
        why := "制限の目的と根拠が書かれていない（資源の不足のために緩めるなら、原因の説明か、使用量が仕事に見合うと調べた結果か、戻す条件が無い）。" }] },
  { principle := "F-2", number := 1, start := "処理を速くしたり、メモリを減らし", use := .judged
    why := "結果の使い道は、使う人と処理をたどって分かる。必要とする要求か保証の有無は、A-6 の条件 1 の規則が問う。" },
  { principle := "F-2", number := 2, start := "同じ結果と保証を得るのに要らない", use := .judged
    why := "要らない計算や保持かどうかは、処理の中身を読んで分かる。" },
  { principle := "F-2", number := 3, start := "入力が大きくなったときの、計算量", use := .judged
    why := "増え方が仕事に見合うかは、処理の目的の理解による。計算量の保証の有無は、F-3 の条件 1 の規則が問う。重い証明は、ビルドの上限と記録で選んで読む。" },
  { principle := "F-2", number := 4, start := "性能のために保証を弱めない。", use := .judged
    why := "読みやすさと効果の釣り合いは、程度の判断である。保証が弱くなることは、G-1 の条件 5 の規則が問う。" },
  { principle := "F-2", number := 5, start := "資源が足りなくなったら、原因を", use := .judged
    why := "原因まで直したか、症状を抑えただけかは、変更と説明を読んで分かる。原因も戻す条件も書かずに上限を緩めることは、F-1 の条件 4 の規則が問う。" },
  { principle := "F-2", number := 6, start := "利用者も負う開発の費用は、製品", use := .judged
    why := "利用者の作業に要る部品かどうかは、取り込みをたどって、使い道を読んで分かる。" },
  { principle := "F-3", number := 1, start := "計算量を保証する対象は、製品全体", use := .byFacts,
    rules := [
      { key := "cost-statement", effect := .investigate
        applies := .both (.is .changesPart) (.both (.is .costMatters) (.no .costStated))
        why := "計算量を保証する対象に当たる処理に、保証も、入力が限られている根拠も、手間が見合わないと判断した理由も、まだ判断していない理由と決める工程も無い。" }] },
  { principle := "F-3", number := 2, start := "形式証明で保証した計算量を、恒久", use := .byFacts,
    rules := [
      { key := "cost-test", effect := .forbid
        applies := .both (.is .keepsTest) (.is .repeatsCostProof)
        why := "証明した計算量を、恒久的な性能テストで重ねて確かめない。" }] },
  { principle := "F-3", number := 3, start := "性能の実測は、時間やメモリを使っ", use := .judged
    why := "測った目的は、報告の文を読んで分かる。" },
  { principle := "F-3", number := 4, start := "計算量を保証する仕組みも、必要最", use := .judged
    why := "仕組みの負担が保証の価値に見合うかは、程度の判断である。仕組みを増やすことは、A-2 の条件 1 の規則が問う。" },
  { principle := "F-3", number := 5, start := "計算量の上限は、製品が実際に動", use := .judged
    why := "数え方が、かかる計算を隠していないかは、操作の作りを読んで分かる。" },
  { principle := "F-3", number := 6, start := "変更によって計算量の上限が成り", use := .judged
    why := "上限が選ばれた処理の入口から述べられているか、届かない範囲が書かれているかは、命題と処理を読み比べて分かる。" },
  { principle := "G-1", number := 1, start := "今ある判断原則から 1 通り", use := .byFacts,
    rules := [
      { key := "determined", effect := .delegate
        applies := .is .determined
        why := "いまの原則から答えが 1 通りに決まる。" }] },
  { principle := "G-1", number := 2, start := "原則を満たす案が複数あり、目", use := .byFacts,
    rules := [
      { key := "free-choice", effect := .delegate
        applies := .both (.no .differs) (.both (.no .userRisk) (.no .costly))
        why := "選べる案のあいだに、実質的な違いも重大な影響の違いも無く、後から妥当な費用で変えられる。" },
      { key := "real-difference", effect := .owner
        applies := .both (.undecided .differs) (.no .determined)
        why := "選べる案のあいだに実質的な違いがあり、原則から 1 通りに決まらない。" },
      { key := "serious-effect", effect := .owner
        applies := .both (.undecided .userRisk) (.no .determined)
        why := "選べる案のあいだに、安全や利用者への影響の重大な違いがあり、原則から 1 通りに決まらない。" }] },
  { principle := "G-1", number := 3, start := "複数の案から選んだ理由は必要", use := .judged
    why := "理由を残す価値があるかは、後の見直しの見込みによる。" },
  { principle := "G-1", number := 4, start := "一度判断された論点や、実装者", use := .byFacts,
    rules := [
      { key := "already-decided", effect := .delegate
        applies := .is .covered
        why := "この選択を決めた記録があり、それに従う。もう一度は尋ねない。" }] },
  { principle := "G-1", number := 5, start := "原則どうしの衝突、新しい製品", use := .byFacts,
    rules := [
      { key := "weaker-guarantee", effect := .owner
        applies := .undecided .losesGuarantee
        why := "保証が実質的に弱くなり、それを認めた決定の記録が無い。" },
      { key := "wider-trust", effect := .owner
        applies := .undecided .widensTrust
        why := "重要な信頼境界が広がり、それを認めた決定の記録が無い。" },
      { key := "new-policy", effect := .owner
        applies := .undecided .newPolicy
        why := "製品の方針を新しく決めることになる。" },
      { key := "principles-disagree", effect := .owner
        applies := .undecided .conflict
        why := "原則どうしが違う答えを示す。" },
      { key := "against-decision", effect := .owner
        applies := .undecided .againstDecision
        why := "これまでの決定と違うことをするか、例外を作る。" },
      { key := "user-constraint", effect := .owner
        applies := .undecided .userFlow
        why := "利用者の作業の流れ、課す制約、または対応する OS が変わる。" },
      { key := "approval", effect := .owner
        applies := .undecided .approves
        why := "完了・合格・承認の判断は、オーナーだけが行う。" }] },
  { principle := "G-1", number := 6, start := "判断事項は、原則から自律的に", use := .judged
    why := "報告の区分は、判定の結果から機械的に作る（Principles.Decision.Report）。中身が代表例として適切かは、人が見る。" },
  { principle := "G-1", number := 7, start := "実装の方式・順序・内部の構成", use := .byFacts,
    rules := [
      { key := "method", effect := .delegate
        applies := .is .methodOnly
        why := "実装の方式・順序・時期などだけの選択で、保証も要求も変えない。" }] },
  { principle := "G-2", number := 1, start := "CI や長い検査の間は、結果", use := .notWorth
    why := "作業の進め方の習慣で、判断事項ごとに問う意味が無い。" },
  { principle := "G-2", number := 2, start := "人が操作しない処理を、入力待", use := .notWorth
    why := "起動の仕方の習慣で、判断事項ごとに問う意味が無い。" },
  { principle := "G-2", number := 3, start := "時間のかかる処理には、進み具", use := .notWorth
    why := "起動の仕方の習慣で、CI の設定に書いてある時間の上限で足りる。" },
  { principle := "G-2", number := 4, start := "作業を終えるときは、動かした", use := .notWorth
    why := "終わりの片付けは、実際の処理の一覧を見て行う。申告を形式化しても確かめたことにならない（B-2 の条件 7）。" },
  { principle := "G-2", number := 5, start := "検査の力を、作った人が知らな", use := .byFacts,
    rules := [
      { key := "check-role", effect := .investigate
        applies := .both (.is .dropsCheck) (.no .roleCovered)
        why := "除く検査だけが持つ役割が残っていないかが、確かめられていない。" }] },
  { principle := "G-2", number := 6, start := "検査の期待値を、検査の対象と", use := .judged
    why := "期待値と対象が同じ誤りを共有するかは、両方の由来を読んで分かる。" },
  { principle := "G-2", number := 7, start := "わざと誤りを入れた検査用の成", use := .notWorth
    why := "検査の前後の識別値の比較で足り、判断の規則にする必要が無い。" },
  { principle := "G-2", number := 8, start := "検査は、変更によって保証が失わ", use := .judged
    why := "その変更で保証が失われうるかは、変更の中身と検査の役割を読んで分かる。" },
  { principle := "G-3", number := 1, start := "開発作業の進め方を決めるとき", use := .notWorth
    why := "残量の確認は、計算機の実際の値を見て行う。申告を形式化しても確かめたことにならない（B-2 の条件 7）。" },
  { principle := "G-3", number := 2, start := "長い作業や資源を多く使う作業", use := .notWorth
    why := "残量の確認は、計算機の実際の値を見て行う。申告を形式化しても確かめたことにならない（B-2 の条件 7）。" },
  { principle := "G-3", number := 3, start := "要らなくなった一時ファイルと", use := .notWorth
    why := "残量の確認は、計算機の実際の値を見て行う。申告を形式化しても確かめたことにならない（B-2 の条件 7）。" },
  { principle := "G-3", number := 4, start := "異常な終わり方を確かめる検査", use := .notWorth
    why := "残量の確認は、計算機の実際の値を見て行う。申告を形式化しても確かめたことにならない（B-2 の条件 7）。" },
  { principle := "G-3", number := 5, start := "AI の作業の並列数と、計算機", use := .notWorth
    why := "作業の進め方の習慣で、判断事項ごとに問う意味が無い。" },
  { principle := "G-3", number := 6, start := "尽きると計算機の全体が止まる", use := .notWorth
    why := "上限が効いているかは、計算機の実際の値を見て分かる。申告を形式化しても確かめたことにならない（B-2 の条件 7）。" },
  { principle := "G-4", number := 1, start := "問題が起きたら、影響の範囲を", use := .judged
    why := "影響が及ぶ範囲と安全の見極めは、その場の事実の解釈である。" },
  { principle := "G-4", number := 2, start := "原因の調査・暫定の対処・恒久", use := .judged
    why := "並行できるかは、作業の依存の理解による。" },
  { principle := "G-4", number := 3, start := "作業を止める必要があるときは", use := .judged
    why := "必要最小限かは、影響の範囲の判断による。" },
  { principle := "G-4", number := 4, start := "データの消失や環境の破損など", use := .judged
    why := "危険の有無は、その場の事実の解釈である。急ぐ報告は、判定に関わらず先頭に出す。" },
  { principle := "G-4", number := 5, start := "分担した作業は、途中で止まっ", use := .notWorth
    why := "引き継げるかは、残されたコミットと記録を実際に見て分かる。申告を形式化しても確かめたことにならない（B-2 の条件 7）。" },
  { principle := "G-5", number := 1, start := "必要と決まった作業を、今の工", use := .byFacts,
    rules := [
      { key := "downgrade", effect := .forbid
        applies := .is .downgrades
        why := "必要と決まった作業を、決まっていない候補に戻さない。" }] },
  { principle := "G-5", number := 2, start := "必要と決まった作業は、依存関", use := .judged
    why := "割り当てが適切かは、依存と手戻りの見積もりによる。" },
  { principle := "G-5", number := 3, start := "実施の時期を調整するだけで、", use := .judged
    why := "時期だけの調整かは、G-1 の条件 7 の規則が同じ質問で問う。" },
  { principle := "G-6", number := 1, start := "オーナーの判断を受けたら、今", use := .judged
    why := "原則で決められたかは、過去の判断事項を現在の規則に当てて比べられるが、理由の説明は人が書く。" },
  { principle := "G-6", number := 2, start := "取り出せる一般的な原則がある", use := .judged
    why := "一般化できるかは、意味の判断である。" },
  { principle := "G-6", number := 3, start := "個別の判断を、根拠なく広い許", use := .judged
    why := "広げ過ぎかは、決定の文の解釈である。" },
  { principle := "G-6", number := 4, start := "新しい原則は、オーナーが認め", use := .byFacts,
    rules := [
      { key := "new-principle", effect := .owner
        applies := .undecided .newPrinciple
        why := "原則を足すか変えることを認めた決定の記録が無い。" }] },
  { principle := "G-7", number := 1, start := "Flowtract 自身が決", use := .byFacts,
    rules := [
      { key := "permanent-test", effect := .owner
        applies := .undecided .keepsTest
        why := "恒久的なテストを足すか残すことは、対象・理由・費用を示して、オーナーが決める。" }] },
  { principle := "G-7", number := 2, start := "自作の接続の部分には契約を明", use := .judged
    why := "契約の成立に影響するかは、変更の中身による。どの確認が要るかは Principles.Checks が選ぶ。" },
  { principle := "G-7", number := 3, start := "形式化していない自前の判断を", use := .byFacts,
    rules := [
      { key := "logic-to-trust", effect := .forbid
        applies := .is .trustsOwnLogic
        why := "自前の判断は、証明するか、未完了の作業として残し、検証の成立の根拠にしない。信頼境界に移して検査を減らさない。" }] },
  { principle := "G-7", number := 4, start := "不具合の再現や調査のための実", use := .judged
    why := "実験か恒久的なテストかは、残した後の使い方による。残すなら、条件 1 の規則が問う。" },
  { principle := "G-7", number := 5, start := "検査の件数を、品質の代わりの", use := .judged
    why := "件数を基準として使っているかは、報告の文を読んで分かる。" },
  { principle := "G-7", number := 6, start := "Flowtract 自身が行う意味の変換", use := .judged
    why := "どの処理が意味を変え、どこで必要かは、処理の中身を読んで分かる。証明していない処理を信頼することは、G-1 の条件 5 の規則が問う。" },
  { principle := "H-1", number := 1, start := "利用者が依存先に指定できる公", use := .byFacts,
    rules := [
      { key := "published-version", effect := .forbid
        applies := .is .changesPublished
        why := "公開した版の中身を、同じ名前のまま変えない。" }] },
  { principle := "H-1", number := 2, start := "直す必要があるときは、新しい", use := .byFacts,
    rules := [
      { key := "new-version", effect := .investigate
        applies := .both (.is .breaksCompat) (.no .versionRenewed)
        why := "使えなくなるものがあるのに、形式や版の番号が新しくなっていない。" }] },
  { principle := "H-1", number := 3, start := "正式リリースの前は、既存の開発版", use := .judged
    why := "互換性のためだけの部分かどうかは、その部分を必要とする要求をたどって分かる。使えなくなる形式の版を新しくしたかは、条件 2 の規則が問う。" },
  { principle := "H-2", number := 1, start := "意図して提供する利用者向けの", use := .judged
    why := "意図して提供した機能かどうかは、作った経緯による。" },
  { principle := "H-2", number := 2, start := "既存の機能を削除・変更すると", use := .byFacts,
    rules := [
      { key := "feature-checked", effect := .investigate
        applies := .both (.is .removesFeature) (.no .effectChecked)
        why := "無くなる機能に対応する要件への影響が、確かめられていない。" },
      { key := "feature-removed", effect := .owner
        applies := .undecided .removesFeature
        why := "利用者向けの機能を無くすことを認めた決定の記録が無い。" }] },
  { principle := "H-2", number := 3, start := "書き直しや移行の前後で、利用", use := .judged
    why := "違いが意図したものかは、作った人の説明による。比べること自体は検査が行う。" }]

/-- 意味: 登録された判断の規則のすべて。 -/
def rules : List Rule := rows.flatMap (·.rules)

/-- The condition a rule belongs to, as people cite it. -/
def Row.cite (r : Row) : String := s!"{r.principle} の条件 {r.number}「{r.start}…」"

def citeOf (key : String) : String :=
  match rows.find? fun r => r.rules.any (·.key == key) with
  | some r => r.cite
  | none => ""

end Principles.Decision
