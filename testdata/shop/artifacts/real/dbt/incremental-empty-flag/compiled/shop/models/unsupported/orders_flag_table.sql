

SELECT
  order_id,
  customer_id
FROM (select * from `flowtract-fixture`.`raw`.`orders` where false limit 0)
