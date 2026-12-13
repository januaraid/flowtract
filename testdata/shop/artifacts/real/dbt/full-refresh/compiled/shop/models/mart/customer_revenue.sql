

SELECT
  c.customer_id,
  c.country,
  SUM(o.amount_cents) AS revenue_cents
FROM `flowtract-fixture`.`staging`.`stg_customers` AS c
INNER JOIN `flowtract-fixture`.`mart`.`valid_orders` AS o
  ON o.customer_id = c.customer_id
GROUP BY c.customer_id, c.country