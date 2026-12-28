

-- A DATETIME column, one partition per day.
SELECT
  sale_id,
  sold_local,
  amount_cents
FROM `flowtract-fixture`.`raw`.`sales`
WHERE sold_local IS NOT NULL
  AND NOT is_cancelled