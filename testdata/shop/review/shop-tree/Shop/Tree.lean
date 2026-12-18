import Flowtract.Catalog

/-!
# The purposes, goals and means of the fictional shop (a review project)

The purpose tree of the review project `shop-tree` (scripts/review_projects.py): the shop fixture
with purposes, goals and means written over its three requirements, so that the catalog shows the
state of proof on the purpose tree when a saved verification result corresponds. Everything is
fictional; there is no real data or business behind it.

架空のショップの目的・目標・手段。データだけで、命題ではない。
-/

namespace Shop.Tree

open Flowtract.Catalog

/-- 意味: 架空のショップの目的・目標・手段。最終テーブル `mart.valid_orders` の 3 つの要件を挙げる。 -/
def purposes : List Purpose := [
  { id := "P", kind := "purpose", title := "有効な注文の一覧を、売上の集計に安心して使える",
    about := "集計の担当者が、注文の一覧を見直さずに売上を集計できる状態にする。" },
  { id := "G1", kind := "goal", parent := "P", title := "一覧に載る注文は、すべて正しい注文である" },
  { id := "G1-1", kind := "means", parent := "G1", title := "金額と取消の状態で、注文を選ぶ",
    requirements := [
      { target := "flowtract-fixture.mart.valid_orders", id := "R-01" },
      { target := "flowtract-fixture.mart.valid_orders", id := "R-02" }] },
  { id := "G2", kind := "goal", parent := "P", title := "有効な注文は、一覧から漏れない" },
  { id := "G2-1", kind := "means", parent := "G2", title := "有効な注文を、すべて一覧に入れる",
    requirements := [
      { target := "flowtract-fixture.mart.valid_orders", id := "R-03" },
      { target := "flowtract-fixture.mart.valid_orders", id := "R-02" }] }
]

end Shop.Tree
