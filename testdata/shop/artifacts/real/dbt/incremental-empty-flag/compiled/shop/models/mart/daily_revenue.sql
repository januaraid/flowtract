

SELECT
  order_date,
  SUM(amount_cents) AS revenue_cents,
  COUNT(*) AS order_count
FROM (select * from `flowtract-fixture`.`staging`.`stg_orders` where false limit 0)
GROUP BY order_date