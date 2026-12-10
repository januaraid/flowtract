import Sales.Schema

/-!
# 共通定義

複数の最終テーブルの要件から参照される定義。ここを変えると、参照しているすべての
要件に影響する可能性がある。
-/

namespace Sales

/-- **集計の対象になる受注**: 取消済みでないもの。 -/
def validOrders (s : Sources) : List Order :=
  s.orders.filter fun o => !o.cancelled

/-- 受注通貨の為替レート。レートが無い通貨は 0 として扱う。 -/
def rateOf (s : Sources)
    (currency : String) : Int :=
  match s.rates.find? (·.currency == currency) with
  | some r  => r.toJpy
  | none    => 0

/-- **受注の円換算額**: 金額に、受注通貨の為替レートを掛けたもの。 -/
def jpy (s : Sources) (o : Order) : Int := o.amount * rateOf s o.currency

/-- 合計。 -/
def total (xs : List Int) : Int := xs.foldl (· + ·) 0

/-- 何も無ければ合計は 0 である。 -/
theorem total_nil : total [] = 0 := by
  rfl

/-- 前提: 受注 ID に重複が無い。 -/
def UniqueOrderIds (s : Sources) : Prop := (s.orders.map (·.orderId)).Nodup

/-- 前提: すべての受注通貨に為替レートがある。 -/
def RatesComplete (s : Sources) : Prop :=
  ∀ o ∈ s.orders, ∃ r ∈ s.rates, r.currency = o.currency

/-- 前提: すべての受注の担当者が、営業担当者テーブルにいる。 -/
def RepsComplete (s : Sources) : Prop :=
  ∀ o ∈ s.orders, ∃ r ∈ s.reps, r.repId = o.repId

/-- 前提: 営業担当者テーブルで、担当者 ID に重複が無い。 -/
def UniqueReps (s : Sources) : Prop := (s.reps.map (·.repId)).Nodup

end Sales
