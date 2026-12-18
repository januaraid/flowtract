import Sales.Pipeline

/-! # `mart.daily_sales` の要件 -/

namespace Sales.DailySales

/-- 題名: どの入力でも、日次売上のテーブルには同じ日の行が 2 つ以上無い

**同じ日の行は 1 つだけである。** 日ごとの売上が二重に数えられない。 -/
def oneRowPerDay : Prop :=
  ∀ (s : Sources), ((dailySales s).map (·.day)).Nodup

/-- 題名: 受注 ID に重複が無く為替レートがそろっていれば、日次売上の金額の合計は、対象の受注の円換算額の合計に等しい

**集計の前後で金額の合計が変わらない。** 最終テーブルの金額の合計は、対象の受注の
円換算額の合計に等しい。 -/
def totalPreserved : Prop :=
  ∀ (s : Sources), UniqueOrderIds s → RatesComplete s →
    total ((dailySales s).map (·.amountJpy)) = total ((validOrders s).map (jpy s))

/-- 題名: 対象の受注のどれについても、その受注日の行が日次売上のテーブルにある

**対象の受注がある日は、必ず行がある。** -/
def everyDayCovered : Prop :=
  ∀ (s : Sources) (o : Order), o ∈ validOrders s → ∃ r ∈ dailySales s, r.day = o.day

end Sales.DailySales
