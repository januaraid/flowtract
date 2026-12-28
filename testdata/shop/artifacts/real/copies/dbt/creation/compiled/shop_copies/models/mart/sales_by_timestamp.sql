

-- A TIMESTAMP column, one partition per day.
SELECT
  sale_id,
  sold_at,
  amount_cents
FROM `flowtract-fixture`.`raw`.`sales`
WHERE sold_at IS NOT NULL
  AND NOT is_cancelled