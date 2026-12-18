import Sales.Common

/-! # 特定の最終テーブルに紐づかない要件 -/

namespace Sales.General

/-- 題名: 為替レートがどれも 0 以上なら、対象の受注の円換算額はどれも 0 以上である

**円換算額は負にならない。** 為替レートが負でなければ、対象の受注の円換算額は
0 以上である。 -/
def jpyNonNegative : Prop :=
  ∀ (s : Sources), (∀ r ∈ s.rates, 0 ≤ r.toJpy) → ∀ o ∈ validOrders s, 0 ≤ jpy s o

/-- 題名: 対象の受注は、どれも入力の受注にある

**対象の受注は、入力の受注の一部である。** 集計が、入力に無い受注を作り出さない。 -/
def validAreOrders : Prop :=
  ∀ (s : Sources), ∀ o ∈ validOrders s, o ∈ s.orders

end Sales.General
