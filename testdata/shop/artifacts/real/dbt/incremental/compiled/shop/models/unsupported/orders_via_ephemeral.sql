

with __dbt__cte__eph_recent_orders as (


SELECT
  order_id,
  customer_id,
  amount_cents
FROM `flowtract-fixture`.`raw`.`orders`
WHERE ordered_at >= TIMESTAMP '2024-01-01 00:00:00+00'
) SELECT
  customer_id,
  SUM(amount_cents) AS revenue_cents
FROM __dbt__cte__eph_recent_orders
GROUP BY customer_id