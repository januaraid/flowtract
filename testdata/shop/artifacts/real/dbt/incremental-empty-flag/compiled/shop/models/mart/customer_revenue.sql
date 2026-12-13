

SELECT
  c.customer_id,
  c.country,
  SUM(o.amount_cents) AS revenue_cents
FROM (select * from `flowtract-fixture`.`staging`.`stg_customers` where false limit 0) AS c
INNER JOIN (select * from `flowtract-fixture`.`mart`.`valid_orders` where false limit 0) AS o
  ON o.customer_id = c.customer_id
GROUP BY c.customer_id, c.country