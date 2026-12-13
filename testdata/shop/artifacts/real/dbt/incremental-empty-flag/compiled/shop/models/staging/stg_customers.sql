

SELECT
  customer_id,
  country
FROM (select * from `flowtract-fixture`.`raw`.`customers` where false limit 0)
WHERE NOT is_test