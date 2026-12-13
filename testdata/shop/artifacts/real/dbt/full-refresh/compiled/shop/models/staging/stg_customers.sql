

SELECT
  customer_id,
  country
FROM `flowtract-fixture`.`raw`.`customers`
WHERE NOT is_test