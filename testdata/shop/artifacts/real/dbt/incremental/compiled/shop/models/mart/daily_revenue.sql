

SELECT
  order_date,
  SUM(amount_cents) AS revenue_cents,
  COUNT(*) AS order_count
FROM `flowtract-fixture`.`staging`.`stg_orders`
GROUP BY order_date