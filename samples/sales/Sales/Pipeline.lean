import Sales.Common

/-!
# 最終テーブルのモデル

3 つの最終テーブルが入力から何を計算するかを、Lean の関数として書いたもの。

**このサンプルでは手で書いてある。** 製品では、公式 CLI がコンパイルした SQL から
決定論的に変換される部分であり、その変換と検証エンジンはまだ実装されていない。
したがって、このサンプルの要件は「証明済み」ではない。
-/

namespace Sales

/-- `mart.daily_sales`: 対象の受注を日ごとに集計する。 -/
def dailySales (s : Sources) : List DailyRow :=
  ((validOrders s).map (·.day)).eraseDups.map fun d =>
    { day := d, amountJpy := total (((validOrders s).filter (·.day == d)).map (jpy s)) }

/-- `mart.monthly_revenue`: 対象の受注を月ごとに集計する。 -/
def monthlyRevenue (s : Sources) : List MonthlyRow :=
  ((validOrders s).map (·.month)).eraseDups.map fun m =>
    { month := m, amountJpy := total (((validOrders s).filter (·.month == m)).map (jpy s)) }

/-- `mart.rep_performance`: 営業担当者ごとに、対象の受注の金額と件数を集計する。
担当者テーブルと結合する。 -/
def repPerformance (s : Sources) : List RepRow :=
  s.reps.map fun r =>
    let own := (validOrders s).filter (·.repId == r.repId)
    { repId := r.repId, region := r.region, amountJpy := total (own.map (jpy s))
      orders := own.length }

end Sales
