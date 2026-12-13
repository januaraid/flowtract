

SELECT
  event_id,
  order_id,
  occurred_at
FROM (select * from `flowtract-fixture`.`raw`.`order_events` where false limit 0)

WHERE occurred_at >= TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 2 DAY)
