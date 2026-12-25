import Flowtract.Verify
import Flowtract.Spec
import ShopViews.Inputs

/-!
# ShopViews.Requirements — a column of a logical view that is a NULL array

A table stores a NULL array as an empty one. A logical view stores nothing: another statement that reads this view gets NULL.
-/

namespace ShopViews

open Flowtract Flowtract.GoogleSql.Core

/-- 題名: どの行でも、クーポンの一覧は NULL である -/
def couponsNotRecorded : ReqDef :=
  { target := "flowtract-fixture.mart.customer_coupons"
    columns := [⟨"customer_id", .int64⟩, ⟨"coupon_ids", .array .int64⟩]
    post := fun _ output => ∀ row ∈ output, row[1]? = some none }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.mart.customer_coupons"
      title := "顧客ごとのクーポン"
      requirements :=
        [ { id := "COUPON-01"
            title := "まだ記録していないクーポンの一覧は、空の一覧と区別できる。"
            conditions :=
              [ { text := "このビューを読む SQL は、クーポンの一覧として、空の配列ではなく NULL を得る。"
                  propositions := [ { id := "COUPON-01.not-recorded", statement := ``ShopViews.couponsNotRecorded } ]
                  description := {
                    summary := "ビューの行は保存されないので、NULL の配列は NULL のままである。テーブルに書くと、空の配列になる。"
                    scene := some {
                      who := "クーポンの利用状況を集計する分析担当者"
                      situation := "クーポンを 1 枚も持たない顧客と、まだ記録の無い顧客を分けて数えようとしている"
                      wants := "`coupon_ids IS NULL` で、記録の無い顧客を選べる" } } } ] } ] } ]

end ShopViews
