/-!
# 入力テーブルと最終テーブルの型

架空の営業データ基盤のサンプル。受注（`Order`）、営業担当者（`Rep`）、為替レート
（`Rate`）を入力とし、3 つの最終テーブルを作る。実在のデータや業務は含まない。
-/

namespace Sales

/-- 受注 1 件。 -/
structure Order where
  /-- 受注 ID。 -/
  orderId : Nat
  /-- 営業担当者の ID。 -/
  repId : Nat
  /-- 受注日（通し日）。 -/
  day : Nat
  /-- 受注月（通し月）。 -/
  month : Nat
  /-- 金額（受注通貨の最小単位）。 -/
  amount : Int
  /-- 受注通貨。 -/
  currency : String
  /-- 取消済みか。 -/
  cancelled : Bool

/-- 営業担当者。 -/
structure Rep where
  repId : Nat
  /-- 担当地域。 -/
  region : String

/-- 為替レート: 受注通貨 1 単位あたりの円。 -/
structure Rate where
  currency : String
  toJpy : Int

/-- 入力テーブルの全体。 -/
structure Sources where
  orders : List Order
  reps : List Rep
  rates : List Rate

/-- 最終テーブル `mart.daily_sales` の 1 行: 日ごとの売上。 -/
structure DailyRow where
  day : Nat
  amountJpy : Int

/-- 最終テーブル `mart.monthly_revenue` の 1 行: 月ごとの売上。 -/
structure MonthlyRow where
  month : Nat
  amountJpy : Int

/-- 最終テーブル `mart.rep_performance` の 1 行: 担当者ごとの実績。 -/
structure RepRow where
  repId : Nat
  region : String
  amountJpy : Int
  /-- 受注件数。 -/
  orders : Nat

end Sales
