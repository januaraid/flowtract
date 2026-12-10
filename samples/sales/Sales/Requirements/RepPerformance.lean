import Sales.Pipeline

/-! # `mart.rep_performance` の要件 -/

namespace Sales.RepPerformance

/-- **同じ担当者の行は 1 つだけである。** 担当者テーブルに重複が無ければ、結合によって
行が増えない。 -/
def oneRowPerRep : Prop :=
  ∀ (s : Sources), UniqueReps s → ((repPerformance s).map (·.repId)).Nodup

/-- **担当者との紐付けが失われない。** 対象の受注の担当者は、必ず最終テーブルにいる
（結合による意図しない欠落が無い）。 -/
def noOrderLost : Prop :=
  ∀ (s : Sources), RepsComplete s →
    ∀ o ∈ validOrders s, ∃ r ∈ repPerformance s, r.repId = o.repId

/-- **受注件数が保存される。** 担当者ごとの件数の合計は、対象の受注の件数に等しい。 -/
def orderCountPreserved : Prop :=
  ∀ (s : Sources), RepsComplete s → UniqueReps s →
    ((repPerformance s).map (·.orders)).foldl (· + ·) 0 = (validOrders s).length

/-- **地域は担当者テーブルのとおりである。** -/
def regionFromMaster : Prop :=
  ∀ (s : Sources), ∀ r ∈ repPerformance s, ∃ m ∈ s.reps, m.repId = r.repId ∧ m.region = r.region

end Sales.RepPerformance
