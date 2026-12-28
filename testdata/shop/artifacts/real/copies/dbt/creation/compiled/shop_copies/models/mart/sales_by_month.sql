

-- A DATE column, one partition per month.
SELECT
  sale_id,
  sold_on,
  amount_cents
FROM `flowtract-fixture`.`raw`.`sales`
WHERE sold_on IS NOT NULL
  AND NOT is_cancelled