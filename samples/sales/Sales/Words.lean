import Flowtract.Reading.Ja
import Sales.Index

/-!
# 読み下しの言葉

要件カタログが命題を日本語で読み下すときの、このサンプルの定義・項目・変数の呼び方。
定義も証明も変えず、ほかのモジュールはこのモジュールを読み込まない（無ければ、読み下しは
Lean の名前で示す）。読み下しが命題に戻ることはカタログを作るたびに確かめられる。言葉が
定義の意味を正しく述べているかは、人が判断する。
-/

namespace Sales

-- 入力テーブル
reading_noun sourcesWords : "入力テーブルの全体" := Sources
reading_noun orderWords : "受注" := Order
reading_noun repWords : "営業担当者" := Rep
reading_noun rateWords : "為替レート" := Rate
reading_phrase sourcesOrders (s : Sources) : "{s}の受注テーブル" := s.orders
reading_phrase sourcesReps (s : Sources) : "{s}の営業担当者テーブル" := s.reps
reading_phrase sourcesRates (s : Sources) : "{s}の為替レートテーブル" := s.rates
reading_phrase orderOrderId (o : Order) : "{o}の受注ID" := o.orderId
reading_phrase orderRepId (o : Order) : "{o}の担当者ID" := o.repId
reading_phrase orderDay (o : Order) : "{o}の受注日" := o.day
reading_phrase orderMonth (o : Order) : "{o}の受注月" := o.month
reading_phrase orderAmount (o : Order) : "{o}の金額" note "受注通貨の最小単位。" := o.amount
reading_phrase orderCurrency (o : Order) : "{o}の受注通貨" := o.currency
reading_phrase orderCancelled (o : Order) : "{o}の取消済みの印" := o.cancelled
reading_phrase repRepId (r : Rep) : "{r}の担当者ID" := r.repId
reading_phrase repRegion (r : Rep) : "{r}の担当地域" := r.region
reading_phrase rateCurrency (r : Rate) : "{r}の通貨" := r.currency
reading_phrase rateToJpy (r : Rate) : "{r}の円レート" note "通貨 1 単位あたりの円。" := r.toJpy

-- 最終テーブルの行
reading_noun dailyRowWords : "日次売上の行" := DailyRow
reading_noun monthlyRowWords : "月次売上の行" := MonthlyRow
reading_noun repRowWords : "担当者別実績の行" := RepRow
reading_phrase dailyRowMk (d : Nat) (a : Int) : "日が{d}、円換算額が{a}の日次売上の行" := DailyRow.mk d a
reading_phrase monthlyRowMk (m : Nat) (a : Int) : "月が{m}、円換算額が{a}の月次売上の行" := MonthlyRow.mk m a
reading_phrase repRowMk (i : Nat) (g : String) (a : Int) (n : Nat) :
    "担当者IDが{i}、地域が{g}、円換算額が{a}、受注件数が{n}の担当者別実績の行" := RepRow.mk i g a n
reading_phrase dailyRowDay (r : DailyRow) : "{r}の日" := r.day
reading_phrase dailyRowAmount (r : DailyRow) : "{r}の円換算額" := r.amountJpy
reading_phrase monthlyRowMonth (r : MonthlyRow) : "{r}の月" := r.month
reading_phrase monthlyRowAmount (r : MonthlyRow) : "{r}の円換算額" := r.amountJpy
reading_phrase repRowRepId (r : RepRow) : "{r}の担当者ID" := r.repId
reading_phrase repRowRegion (r : RepRow) : "{r}の地域" := r.region
reading_phrase repRowAmount (r : RepRow) : "{r}の円換算額" := r.amountJpy
reading_phrase repRowOrders (r : RepRow) : "{r}の受注件数" := r.orders

-- 共通の定義
reading_phrase validOrdersWords (s : Sources) : "{s}の集計の対象になる受注の一覧"
  note "受注テーブルのうち、取消済みでなく、金額が負でない受注（受注テーブルの順のまま）。" := validOrders s
reading_phrase rateOfWords (s : Sources) (c : String) : "{s}の為替レートテーブルにある、{c}の円レート"
  note "その通貨の最初の為替レートの円レート。その通貨のレートが無ければ 0。" := rateOf s c
reading_phrase jpyWords (s : Sources) (o : Order) : "{s}の為替レートによる{o}の円換算額"
  note "受注の金額に、受注通貨の円レート（レートが無ければ 0）を掛けたもの。" := jpy s o
reading_phrase jpyFnWords (s : Sources) : "{s}の為替レートで受注を円換算する関数"
  note "受注を受け取り、その円換算額を返す。" := jpy s
reading_phrase totalWords (xs : List Int) : "{xs}の金額を足し合わせた額" note "空なら 0。" := total xs
reading_phrase uniqueOrderIdsWords (s : Sources) : "{s}の受注テーブルで受注 ID に重複が無い" := UniqueOrderIds s
reading_phrase ratesCompleteWords (s : Sources) : "{s}のどの受注の受注通貨にも為替レートがある" := RatesComplete s
reading_phrase repsCompleteWords (s : Sources) : "{s}のどの受注の担当者も営業担当者テーブルにいる" := RepsComplete s
reading_phrase uniqueRepsWords (s : Sources) : "{s}の営業担当者テーブルで担当者 ID に重複が無い" := UniqueReps s

-- 最終テーブル
reading_phrase dailySalesWords (s : Sources) : "{s}から作る日次売上のテーブル（mart.daily_sales）"
  note "集計の対象になる受注の受注日ごとに 1 行。金額は、その日の受注の円換算額の合計。" := dailySales s
reading_phrase monthlyRevenueWords (s : Sources) : "{s}から作る月次売上のテーブル（mart.monthly_revenue）"
  note "集計の対象になる受注の受注月ごとに 1 行。金額は、その月の受注の円換算額の合計。" := monthlyRevenue s
reading_phrase repPerformanceWords (s : Sources) : "{s}から作る担当者別実績のテーブル（mart.rep_performance）"
  note "営業担当者テーブルの担当者ごとに 1 行。地域は担当者テーブルのもの、金額と件数は、その担当者の集計の対象になる受注のもの。" := repPerformance s

-- 要件の命題
reading_noun oneRowPerDayWords : "要件『日次売上には同じ日の行が 2 つ以上無い』" := DailySales.oneRowPerDay
reading_noun totalPreservedWords : "要件『日次売上で金額の合計が保たれる』" := DailySales.totalPreserved
reading_noun everyDayCoveredWords : "要件『対象の受注がある日には日次売上の行がある』" := DailySales.everyDayCovered
reading_noun oneRowPerMonthWords : "要件『月次売上には同じ月の行が 2 つ以上無い』" := MonthlyRevenue.oneRowPerMonth
reading_noun agreesWithDailyWords : "要件『月次の合計は日次の合計と一致する』" := MonthlyRevenue.agreesWithDaily
reading_noun inJpyWords : "要件『月次売上の金額は円である』" := MonthlyRevenue.inJpy
reading_noun oneRowPerRepWords : "要件『担当者別実績は同じ担当者の行が 1 つだけ』" := RepPerformance.oneRowPerRep
reading_noun noOrderLostWords : "要件『対象の受注の担当者は担当者別実績にいる』" := RepPerformance.noOrderLost
reading_noun orderCountPreservedWords : "要件『担当者別の件数の合計は対象の受注の件数』" := RepPerformance.orderCountPreserved
reading_noun regionFromMasterWords : "要件『地域は担当者テーブルのとおり』" := RepPerformance.regionFromMaster
reading_noun jpyNonNegativeWords : "要件『対象の受注の円換算額は 0 以上』" := General.jpyNonNegative
reading_noun validAreOrdersWords : "要件『対象の受注は入力の受注の一部』" := General.validAreOrders

-- 変数
reading_names validOrders : s => "入力"
reading_names rateOf : s => "入力", currency => "通貨", x => "為替レートの行", r => "見つかった行"
reading_names jpy : s => "入力", o => "受注"
reading_names total : xs => "金額の一覧", x1 => "途中の合計", x2 => "金額"
reading_names UniqueOrderIds : s => "入力"
reading_names RatesComplete : s => "入力", o => "受注", r => "為替レート"
reading_names RepsComplete : s => "入力", o => "受注", r => "担当者"
reading_names UniqueReps : s => "入力"
reading_names dailySales : s => "入力", d => "受注日", x => "対象の受注", "x#2" => "その日の受注"
reading_names monthlyRevenue : s => "入力", m => "受注月", x => "対象の受注", "x#2" => "その月の受注"
reading_names repPerformance : s => "入力", r => "担当者", own => "担当者の受注"
reading_names DailySales.oneRowPerDay : s => "入力"
reading_names DailySales.totalPreserved : s => "入力"
reading_names DailySales.everyDayCovered : s => "入力", o => "受注", r => "行"
reading_names MonthlyRevenue.oneRowPerMonth : s => "入力"
reading_names MonthlyRevenue.agreesWithDaily : s => "入力"
reading_names MonthlyRevenue.inJpy : s => "入力"
reading_names RepPerformance.oneRowPerRep : s => "入力"
reading_names RepPerformance.noOrderLost : s => "入力", o => "受注", r => "行"
reading_names RepPerformance.orderCountPreserved : s => "入力", x1 => "途中の合計", x2 => "件数"
reading_names RepPerformance.regionFromMaster : s => "入力", r => "行", m => "担当者"
reading_names General.jpyNonNegative : s => "入力", r => "為替レート", o => "受注"
reading_names General.validAreOrders : s => "入力", o => "受注"

end Sales
