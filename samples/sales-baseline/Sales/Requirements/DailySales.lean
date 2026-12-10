import Sales.Pipeline

/-! # `mart.daily_sales` の要件 -/

namespace Sales.DailySales

/-- **同じ日の行は 1 つだけである。** 日ごとの売上が二重に数えられない。 -/
def oneRowPerDay : Prop :=
  ∀ (s : Sources), ((dailySales s).map (·.day)).Nodup

/-- **集計の前後で金額の合計が変わらない。** 最終テーブルの金額の合計は、対象の受注の
円換算額の合計に等しい。 -/
def totalPreserved : Prop :=
  ∀ (s : Sources), UniqueOrderIds s → RatesComplete s →
    total ((dailySales s).map (·.amountJpy)) = total ((validOrders s).map (jpy s))

/-- **対象の受注がある日は、必ず行がある。** -/
def everyDayCovered : Prop :=
  ∀ (s : Sources) (o : Order), o ∈ validOrders s → ∃ r ∈ dailySales s, r.day = o.day

/-- **取消済みの受注しか無い日は、行が無い。** -/
def cancelledExcluded : Prop :=
  ∀ (s : Sources) (d : Nat),
    (∀ o ∈ s.orders, o.day = d → o.cancelled = true) → ∀ r ∈ dailySales s, r.day ≠ d

end Sales.DailySales
