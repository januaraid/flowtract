import Sales.Pipeline

/-! # `mart.monthly_revenue` の要件 -/

namespace Sales.MonthlyRevenue

/-- 題名: どの入力でも、月次売上のテーブルには同じ月の行が 2 つ以上無い

**同じ月の行は 1 つだけである。** -/
def oneRowPerMonth : Prop :=
  ∀ (s : Sources), ((monthlyRevenue s).map (·.month)).Nodup

/-- 題名: 受注 ID に重複が無く為替レートがそろっていれば、月次売上の合計は日次売上の合計に等しい

**月次の合計は、日次の合計と一致する。** 2 つの最終テーブルの数字が食い違わない。 -/
def agreesWithDaily : Prop :=
  ∀ (s : Sources), UniqueOrderIds s → RatesComplete s →
    total ((monthlyRevenue s).map (·.amountJpy)) = total ((dailySales s).map (·.amountJpy))

/-- 題名: 為替レートがそろっていれば、月次売上の合計は、対象の受注の円換算額の合計に等しい

**金額はすべて円である。** 為替レートがそろっていれば、月次の合計は、対象の受注の
円換算額の合計に等しい。 -/
def inJpy : Prop :=
  ∀ (s : Sources), RatesComplete s →
    total ((monthlyRevenue s).map (·.amountJpy)) = total ((validOrders s).map (jpy s))

end Sales.MonthlyRevenue
