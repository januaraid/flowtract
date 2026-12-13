

SELECT
  order_id,
  customer_id,
  amount_cents,
  updated_at
FROM (select * from `flowtract-fixture`.`raw`.`orders` where false limit 0)

WHERE updated_at > (SELECT MAX(updated_at) FROM `flowtract-fixture`.`mart`.`orders_merge_columns`)
