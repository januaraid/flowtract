import Sales.Requirements.DailySales
import Sales.Requirements.MonthlyRevenue
import Sales.Requirements.RepPerformance
import Sales.Requirements.General
import Flowtract.Describe

/-!
# 要件の索引、検証対象、目的・目標

要件カタログが読む 3 つの一覧。どれも作者が書くデータであり、命題ではない。
-/

namespace Sales

/-- 要件を構成する保証の 1 つ。 -/
structure Guarantee where
  title : String
  about : String := ""
  /-- この保証を直接述べる命題。 -/
  statements : List Lean.Name
  /-- 構造化した説明（利用シーンなど）。 -/
  description : Flowtract.Describe.ConditionText := {}

/-- 要件。 -/
structure Requirement where
  id : String
  /-- 検証対象（最終テーブル）。空: 特定のテーブルに紐づかない。 -/
  target : String := ""
  title : String
  category : String := ""
  purpose : String := ""
  subject : String := ""
  guarantees : List Guarantee := []
  /-- 適用範囲 -/
  scope : List String := []
  /-- 保証対象外 -/
  limits : List String := []
  /-- 外部信頼境界 -/
  trust : List String := []

/-- 検証対象（最終テーブル）。 -/
structure Target where
  name : String
  title : String
  about : String := ""

/-- 要件への参照。 -/
structure Ref where
  target : String := ""
  id : String

/-- 目的・目標。 -/
structure Purpose where
  id : String
  title : String
  about : String := ""
  parent : String := ""
  requirements : List Ref := []
  targets : List String := []

def targets : List Target := [
  { name := "mart.daily_sales", title := "日次売上",
    about := "受注を日ごとに集計した売上。経営ダッシュボードの日次グラフが参照する。" },
  { name := "mart.monthly_revenue", title := "月次売上",
    about := "受注を月ごとに集計した売上。月次の経営報告が参照する。" },
  { name := "mart.rep_performance", title := "営業担当者別実績",
    about := "営業担当者ごとの売上と受注件数。担当者の評価と地域別の分析が参照する。" }
]

def requirements : List Requirement := [
  -- mart.daily_sales
  { id := "R-01", target := "mart.daily_sales", title := "日ごとに 1 行", category := "重複の防止",
    purpose := "同じ日の売上が複数の行に分かれると、グラフや合計で二重に数えられる。日ごとに行が 1 つであることを求める。",
    subject := "最終テーブル mart.daily_sales の、日（day）の列。",
    guarantees := [
      { title := "同じ日の行は 1 つだけである",
        statements := [``Sales.DailySales.oneRowPerDay],
        description := { scene := some {
          who := "日次グラフを見る営業部長"
          situation := "同じ日の棒が 2 本に分かれると、どちらが正しい売上か分からない"
          wants := "1 日 1 本の棒として、前日と比べる" } } }],
    scope := ["入力がどのような内容であっても成り立つことを求める（前提条件なし）。"],
    limits := ["日付の定義（タイムゾーン、締め時刻）が正しいこと。日（day）は入力の値をそのまま使う。"] },
  { id := "R-02", target := "mart.daily_sales", title := "集計前後で金額の合計を保存する", category := "金額の正確さ",
    purpose := "集計の途中で金額が増えたり減ったりしないことを求める。日次売上の合計は、対象の受注の円換算額の合計と一致しなければならない。",
    subject := "最終テーブル mart.daily_sales の金額（amountJpy）の合計と、対象の受注の円換算額の合計。",
    guarantees := [
      { title := "金額の合計が、対象の受注の円換算額の合計に等しい",
        about := "受注 ID に重複が無く、すべての受注通貨に為替レートがある場合について求める。",
        statements := [``Sales.DailySales.totalPreserved],
        description := { scene := some {
          who := "月末に売上を締める経理担当者"
          situation := "日次売上の合計を、受注の一覧から出した合計と突き合わせる"
          wants := "差が無いことを確かめて、締めの数字を確定する" } } }],
    scope := ["受注 ID が一意で、為替レートがそろっている入力。"],
    limits := ["受注 ID が重複している入力、為替レートが欠けている入力については、何も保証しない。",
               "為替レートそのものが正しいこと。"],
    trust := ["受注 ID の一意性と為替レートの網羅は、Flowtract の外で確かめる前提である。"] },
  { id := "R-03", target := "mart.daily_sales", title := "対象の受注がある日を網羅する", category := "欠落の防止",
    purpose := "売上があった日がグラフから抜け落ちないことを求める。",
    subject := "最終テーブル mart.daily_sales の行の有無。",
    guarantees := [
      { title := "対象の受注がある日には、必ず行がある",
        statements := [``Sales.DailySales.everyDayCovered],
        description := { scene := some {
          who := "日次グラフを見る営業部長"
          situation := "ある日の棒が表示されていない"
          wants := "その日は受注が無かったと判断してよいかを知る" } } }],
    limits := ["受注が 1 件も無い日に、金額 0 の行を作ること（この要件は求めていない）。"] },
  -- mart.monthly_revenue
  { id := "R-01", target := "mart.monthly_revenue", title := "月ごとに 1 行", category := "重複の防止",
    purpose := "同じ月の売上が複数の行に分かれないことを求める。",
    subject := "最終テーブル mart.monthly_revenue の、月（month）の列。",
    guarantees := [
      { title := "同じ月の行は 1 つだけである",
        statements := [``Sales.MonthlyRevenue.oneRowPerMonth],
        description := { scene := some {
          who := "月次の経営報告を作る担当者"
          situation := "月ごとの売上を、報告書の表に 1 行ずつ写す"
          wants := "同じ月を二度写さずに済むようにする" } } }] },
  { id := "R-02", target := "mart.monthly_revenue", title := "日次売上と合計が一致する", category := "金額の正確さ",
    purpose := "月次の報告と日次のダッシュボードで、売上の数字が食い違わないことを求める。",
    subject := "mart.monthly_revenue の金額の合計と、mart.daily_sales の金額の合計。",
    guarantees := [
      { title := "月次の合計は、日次の合計に等しい",
        statements := [``Sales.MonthlyRevenue.agreesWithDaily],
        description := { scene := some {
          who := "月次の経営報告を受け取る役員"
          situation := "月次の報告と日次のダッシュボードを、同じ会議で見る"
          wants := "どちらの数字で話しても食い違わないようにする" } } }],
    scope := ["受注 ID が一意で、為替レートがそろっている入力。"],
    limits := ["月ごと・日ごとの内訳が対応すること（合計だけを比べている）。"] },
  { id := "R-03", target := "mart.monthly_revenue", title := "通貨を円に統一する", category := "金額の正確さ",
    purpose := "複数の通貨の受注を、そのまま足し合わせないことを求める。",
    subject := "最終テーブル mart.monthly_revenue の金額（amountJpy）。",
    guarantees := [
      { title := "月次の合計は、対象の受注の円換算額の合計に等しい",
        statements := [``Sales.MonthlyRevenue.inJpy],
        description := { scene := some {
          who := "海外の受注を含む売上を報告する担当者"
          situation := "受注にはドル建てと円建てが混ざっている"
          wants := "月次の金額を、通貨を確かめずに円として報告する" } } }],
    scope := ["すべての受注通貨に為替レートがある入力。"],
    limits := ["為替レートが無い通貨は 0 円として計算される。その入力については何も保証しない。"] },
  -- mart.rep_performance
  { id := "R-01", target := "mart.rep_performance", title := "担当者ごとに 1 行", category := "重複の防止",
    purpose := "担当者テーブルとの結合によって、同じ担当者の行が増えないことを求める。",
    subject := "最終テーブル mart.rep_performance の、担当者 ID（repId）の列。",
    guarantees := [
      { title := "同じ担当者の行は 1 つだけである",
        statements := [``Sales.RepPerformance.oneRowPerRep],
        description := { scene := some {
          who := "担当者の評価をまとめる人事担当者"
          situation := "担当者ごとの実績を、評価表に転記する"
          wants := "1 人の実績が 2 行に分かれて、低く見えることを避ける" } } }],
    scope := ["営業担当者テーブルで、担当者 ID に重複が無い入力。"] },
  { id := "R-02", target := "mart.rep_performance", title := "担当者との紐付けを維持する", category := "欠落の防止",
    purpose := "結合によって、受注が意図せず落ちないことを求める。",
    subject := "対象の受注の担当者と、最終テーブル mart.rep_performance の行。",
    guarantees := [
      { title := "対象の受注の担当者は、必ず最終テーブルにいる",
        statements := [``Sales.RepPerformance.noOrderLost],
        description := { scene := some {
          who := "自分の実績を確かめる営業担当者"
          situation := "受注を取ったのに、実績の表に自分の名前が見当たらない"
          wants := "受注があれば必ず載ると分かった上で、登録の誤りを探す" } } }],
    scope := ["すべての受注の担当者が、営業担当者テーブルにいる入力。"],
    limits := ["担当者テーブルにいない担当者の受注。その受注は最終テーブルに現れない。"] },
  { id := "R-03", target := "mart.rep_performance", title := "受注件数を保存する", category := "欠落の防止",
    purpose := "担当者ごとの件数を合計すると、対象の受注の件数になることを求める。",
    subject := "最終テーブル mart.rep_performance の受注件数（orders）の合計。",
    guarantees := [
      { title := "担当者ごとの件数の合計は、対象の受注の件数に等しい",
        statements := [``Sales.RepPerformance.orderCountPreserved],
        description := { scene := some {
          who := "営業部門の管理者"
          situation := "担当者ごとの件数を足して、部門全体の件数を出す"
          wants := "受注の一覧を数え直さずに、全体の件数を報告する" } } }],
    scope := ["すべての受注の担当者が担当者テーブルにいて、担当者 ID に重複が無い入力。"] },
  { id := "R-04", target := "mart.rep_performance", title := "地域は担当者テーブルのとおり", category := "属性の正確さ",
    purpose := "地域別の分析で、担当者の地域が担当者テーブルと食い違わないことを求める。",
    subject := "最終テーブル mart.rep_performance の地域（region）の列。",
    guarantees := [
      { title := "各行の地域は、担当者テーブルの同じ担当者の地域である",
        statements := [``Sales.RepPerformance.regionFromMaster],
        description := { scene := some {
          who := "地域別の売上を分析する担当者"
          situation := "担当者が異動し、地域が変わることがある"
          wants := "担当者テーブルに登録された地域で集計されていることを前提に比べる" } } }] },
  -- 特定のテーブルに紐づかない要件
  { id := "G-01", title := "円換算額は負にならない", category := "金額の正確さ",
    purpose := "負の売上が集計に入り込まないことを求める。",
    subject := "対象の受注の円換算額。",
    guarantees := [
      { title := "為替レートが負でなければ、対象の受注の円換算額は 0 以上である",
        statements := [``Sales.General.jpyNonNegative],
        description := { scene := some {
          who := "売上の推移を見る担当者"
          situation := "合計が前の日より減っている"
          wants := "負の金額が混ざったためではないと分かった上で、理由を探す" } } }] },
  { id := "G-02", title := "集計は入力に無い受注を作らない", category := "欠落と混入の防止",
    guarantees := [
      { title := "対象の受注は、入力の受注の一部である",
        statements := [``Sales.General.validAreOrders],
        description := { scene := some {
          who := "売上の明細を監査する担当者"
          situation := "集計に含まれた受注を 1 件ずつ元の受注と照らし合わせる"
          wants := "元の受注に無いものが紛れ込んでいないことを前提に進める" } } }] }
]

def purposes : List Purpose := [
  { id := "P", title := "正確な営業実績に基づいて事業判断できる",
    about := "経営と営業部門が、同じ数字を見て判断できる状態にする。" },
  { id := "P-1", parent := "P", title := "営業実績の金額が正確である",
    about := "売上の金額が、受注の内容と一致している。" },
  { id := "P-1-1", parent := "P-1", title := "重複計上を防止する",
    requirements := [
      { target := "mart.daily_sales", id := "R-01" },
      { target := "mart.monthly_revenue", id := "R-01" },
      { target := "mart.rep_performance", id := "R-01" }] },
  { id := "P-1-2", parent := "P-1", title := "集計前後の売上金額を保存する",
    requirements := [
      { target := "mart.daily_sales", id := "R-02" },
      { target := "mart.monthly_revenue", id := "R-02" }] },
  { id := "P-1-3", parent := "P-1", title := "通貨単位を統一する",
    requirements := [
      { target := "mart.monthly_revenue", id := "R-03" },
      { id := "G-01" }] },
  { id := "P-2", parent := "P", title := "営業実績に欠落がない",
    about := "あるはずの売上や受注が、集計から抜け落ちていない。" },
  { id := "P-2-1", parent := "P-2", title := "対象期間のデータを網羅する",
    requirements := [
      { target := "mart.daily_sales", id := "R-03" }] },
  { id := "P-2-2", parent := "P-2", title := "営業担当者との紐付けを維持する",
    targets := ["mart.rep_performance"],
    requirements := [
      { target := "mart.rep_performance", id := "R-02" },
      { target := "mart.rep_performance", id := "R-03" }] },
  { id := "P-2-3", parent := "P-2", title := "データが遅れずに届く",
    about := "日次の数字が、翌営業日の朝までに確定している。" }
]

end Sales
