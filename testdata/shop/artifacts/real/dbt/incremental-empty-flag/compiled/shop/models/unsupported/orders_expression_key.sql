

SELECT
  order_id,
  customer_id,
  amount_cents
FROM (select * from `flowtract-fixture`.`raw`.`orders` where false limit 0)