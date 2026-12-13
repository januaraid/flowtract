SELECT
  order_date,
  SUM(amount_cents) AS revenue_cents
FROM `flowtract-fixture.mart.valid_orders` AS o
INNER JOIN `flowtract-fixture.staging.stg_orders` AS s USING (order_id)
GROUP BY order_date
